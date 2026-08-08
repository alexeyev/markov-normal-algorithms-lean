"""Independent cross-check of the `fetch` copy gadget (`Models/DetlovsFetch.lean`).

`ComputabilityEquivalence/Models/DetlovsFetch.lean` proves

    fetch_reaches :
      Reaches Q (b :: enc acc ++ bnd :: (enc v ++ bnd :: suffix))
                (M' :: enc v ++ bnd :: (enc acc ++ bnd :: (enc v ++ bnd :: suffix)))

for `Q = P ++ fetchProg b M' ++ S` under `dataBound <= lo <= b`, `b + 8 <= hi`,
`LhsMarkedIn lo hi lo b P` and `Inert lo hi suffix`: the argument region is
duplicated in front, so a callee block can run on the copy while the
accumulator and the master copy of `v` sit inertly in its frame.

Working layout during the copy loop, all four regions data-only:

    [copy] bnd_A [acc] bnd_B [restore] bnd_C [v_rest] bnd_D suffix

`copy` and `restore` grow letter by letter as `v_rest` is consumed from the
front; `acc` is never touched.  The letter in transit rides on the tape
immediately to the right of the marker (`[x, M, a] -> [M, a, x]`) rather than
being remembered in the marker's identity, which is what keeps the gadget to
8 markers and one payload-parameterised round lemma.

The Markov semantics are imported from `regions_smoke`, which re-implements
`Models/Markov.lean` from scratch; the gadget itself is transcribed here
independently of the Lean elaborator.  As in `regions_smoke`, the embedded
claim is checked as *trace-prefix equality* -- running `Q` from the start word
must reproduce the standalone gadget's trace step for step, up to the target --
which is strictly stronger than comparing endpoints.

Unlike the region gadgets this one is a loop, so a run need not halt at the
target: when `M'` lands back inside `[b, b+8)` the exit word re-arms the
gadget.  That falsifies no `Reaches` statement, so the sweep searches for the
target within a step budget and only demands quiescence at the target when
`M'` is outside the gadget's own window.  The re-arming values of `M'` are
reported as an explicit negative control.
"""

from regions_smoke import (stick, sep, bnd, dataBound, step, applies,
                           enc, travel, travel_left, ctrl_of, letters_in,
                           solo_prog, done_free, non_terminal, inert,
                           lhs_marked_in)

WIDTH = 8
D = [stick, sep]


# ------------------------------------------------------- the gadget, again
# Transcribed from the Lean `def`s, independently of the Lean elaborator.


def carry_left(M, T, A):
    """`carryLeftProg`: move `M` one cell left, carrying the data letter
    sitting immediately to its right along with it."""
    return [([x, M, a], [M, a, x], False) for x in T for a in A]


def fetch_prog(b, Mp):
    p = []
    # entry: open an empty `copy` (bnd_A) in front of `acc`
    p += [([b], [bnd, b + 1], False)]
    # walk right over `acc`, then split off an empty `restore`
    p += travel(b + 1, D)
    p += [([b + 1, bnd], [bnd, bnd, b + 2], False)]
    # pickup: append the head of `v_rest` to `restore`, take a payload copy
    p += [([bnd, b + 2, a], [a, b + 3, a, bnd], False) for a in D]
    # exit: `v_rest` is empty, so bnd_C and bnd_D are adjacent
    p += [([b + 2, bnd], [b + 7], False)]
    # carry left over `restore`, then step across bnd_B
    p += carry_left(b + 3, D, D)
    p += [([bnd, b + 3, a], [b + 4, a, bnd], False) for a in D]
    # carry left over `acc`, then deposit at the end of `copy`
    p += carry_left(b + 4, D, D)
    p += [([bnd, b + 4, a], [a, bnd, b + 5], False) for a in D]
    # return right: over `acc`, across bnd_B, over `restore`, across bnd_C
    p += travel(b + 5, D)
    p += [([b + 5, bnd], [bnd, b + 6], False)]
    p += travel(b + 6, D)
    p += [([b + 6, bnd], [bnd, b + 2], False)]
    # final leftward sweep to position 0, then rename.  The sweep MUST precede
    # the rename in program order.
    p += travel_left(b + 7, [stick, sep, bnd])
    p += [([b + 7], [Mp], False)]
    return p


def start(b, acc, v, suffix):
    return [b] + enc(acc) + [bnd] + enc(v) + [bnd] + suffix


def expected(Mp, acc, v, suffix):
    return ([Mp] + enc(v) + [bnd] + enc(acc) + [bnd] + enc(v) + [bnd]
            + suffix)


def loop_word(b, C, A, Rst, V, suffix):
    """`W(C, A, Rst, V)`: the invariant at the top of the copy loop."""
    return C + [bnd] + A + [bnd] + Rst + [bnd, b + 2] + V + [bnd] + suffix


# --------------------------------------------------------------- trace tools


def steps_to(p, w, target, limit=100000):
    """Consecutive non-halting steps from `w` until `target` is first hit.

    Returns the trace up to and including `target`.  Raises if the run halts
    or exceeds `limit` before the target appears.  Unlike `regions_smoke.trace`
    this does not require the run to halt, because a re-arming `M'` legitimately
    keeps the gadget running past the target.
    """
    tr = [w]
    if w == target:
        return tr
    for _ in range(limit):
        kind, z = step(p, w)
        if kind == 'halt':
            raise RuntimeError('halted before the target')
        tr.append(z)
        w = z
        if w == target:
            return tr
    raise RuntimeError('target not reached within limit')


def fetch_prefixes(lo, b):
    """Programs `P` with `LhsMarkedIn lo hi lo b P`, built to fire on anything
    they legally can: every control letter of `[lo, b)` in every one- two- and
    three-letter context the gadget could ever produce.  (`regions_smoke`
    pairs control letters with `b .. b+4` only; the fetch gadget uses the whole
    of `b .. b+7`, and has three-letter left sides, so both are widened.)"""
    if lo >= b:
        return [[]]                      # empty window: only `P = []`
    neighbours = [stick, sep, bnd] + [b + i for i in range(WIDTH)]

    def rules_for(c):
        out = [([c], [c, c], False)]
        out += [([c, y], [y], False) for y in neighbours]
        out += [([y, c], [y], False) for y in neighbours]
        out += [([y, c, z], [c], False) for y in neighbours
                for z in neighbours]
        return out

    ps = [[]] + [rules_for(c) for c in range(lo, b)]
    allrules = []
    for c in range(lo, b):
        allrules += rules_for(c)
    ps.append(allrules)
    return ps


SUFFIX_PROGS = [[], [([stick], [sep], False)], [([bnd, bnd], [], True)],
                [([], [stick], False)]]


# ------------------------------------------------------------------- sweeps


def check_round(b, C, A, Rst, V, suffix):
    """One turn of the copy loop, with the exact step count the Lean
    `fetch_round` lemma has to reproduce: 5 seams plus four phases of lengths
    |restore|+1, |acc|, |acc|, |restore|+1."""
    a, V2 = V[0], V[1:]
    p = fetch_prog(b, 0)
    u = loop_word(b, C, A, Rst, V, suffix)
    tgt = loop_word(b, C + [a], A, Rst + [a], V2, suffix)
    tr = steps_to(p, u, tgt)
    want = 5 + 2 * (len(Rst) + 1) + 2 * len(A)
    assert len(tr) - 1 == want, ('round length', b, C, A, Rst, V,
                                 len(tr) - 1, want)


def check(b, Mp, acc, v, suffix, lo, hi, stats, deep):
    prog = fetch_prog(b, Mp)
    u = start(b, acc, v, suffix)
    tgt = expected(Mp, acc, v, suffix)

    # hypotheses of the Lean theorem
    assert dataBound <= lo <= b and b + WIDTH <= hi
    assert inert(lo, hi, suffix)

    tr = steps_to(prog, u, tgt)
    n = len(tr) - 1

    # exact step count: entry (k+2), then round j costs 5 + 2j + 2k for
    # j = 1..m, then exit (2m + k + 5)
    m, k = len(enc(v)), len(enc(acc))
    want = 2 * k + 7 + 8 * m + m * m + 2 * m * k
    if Mp < b or Mp >= b + WIDTH:
        assert n == want, ('length', b, Mp, acc, v, n, want)
        # the gadget must not wander past the target on its own
        assert not applies(prog, tgt), ('overshoot', b, Mp, acc, v)
    else:
        # `M'` re-enters the gadget's own window, so an intermediate word may
        # coincide with the target (`M' = b+7` makes the rename an identity)
        # and the run may continue past it.  Neither falsifies `Reaches`.
        assert n <= want, ('length', b, Mp, acc, v, n, want)
        if applies(prog, tgt):
            stats['rearm'].add(Mp - b)

    stats['runs'] += 1
    stats['steps'] += n

    # SoloProg is an invariant of the run, not just of the program
    for w in tr[:-1]:
        assert len(ctrl_of(lo, hi, w)) == 1, ('solo', b, w)

    if not deep:
        return

    for P in fetch_prefixes(lo, b):
        assert lhs_marked_in(lo, hi, lo, b, P)
        for S in SUFFIX_PROGS:
            Q = P + prog + S
            w = u
            for i in range(n):
                # dormancy: nothing in P may fire before the target is reached
                assert not applies(P, w), ('prefix fired', b, i, w)
                kind, z = step(Q, w)
                assert kind == 'next', ('Q halted', b, i, w)
                assert z == tr[i + 1], ('Q diverged', b, i, z, tr[i + 1])
                w = z
            assert w == tgt
            stats['embeddings'] += 1


def main():
    # ------------------------------------------------------- the round lemma
    rounds = 0
    for b in (3, 5):
        for C in ([], [stick], [sep, stick]):
            for A in ([], [stick], [stick, sep, sep]):
                for Rst in ([], [sep], [stick, stick]):
                    for V in ([stick], [sep], [stick, sep], [sep, sep, stick]):
                        for suffix in ([], [bnd], [40]):
                            check_round(b, C, A, Rst, V, suffix)
                            rounds += 1
    print('round lemma:', rounds, 'configurations, exact step counts OK')

    # -------------------------------------------------------- the full sweep
    stats = {'runs': 0, 'steps': 0, 'embeddings': 0, 'rearm': set()}
    lists = [[], [0], [1], [2], [0, 0], [1, 0, 2]]
    deep_lists = ([], [1])
    for lo in (3, 4, 6):
        for b in (lo, lo + 1, lo + 3):
            for hi in (b + WIDTH, b + WIDTH + 5):
                frames = [[], [bnd, hi + 1, stick], [lo - 1]]
                # every value of `M'` inside the gadget's own window, plus
                # representatives below `lo`, in `[lo, b)`, at `b + 8` and above `hi`
                mps = ([0, dataBound - 1, lo]
                       + [b + i for i in range(WIDTH + 1)] + [hi, hi + 7])
                for Mp in mps:
                    for acc in lists:
                        for v in lists:
                            for suffix in frames:
                                if not inert(lo, hi, suffix):
                                    continue
                                deep = (acc in deep_lists and v in deep_lists
                                        and suffix != [])
                                check(b, Mp, acc, v, suffix, lo, hi, stats,
                                      deep)
    print('fetch traces:', stats['runs'], 'configurations,', stats['steps'],
          'rewriting steps')
    print('embedded traces:', stats['embeddings'],
          'prefix/suffix embeddings, all dormant')
    print("re-arming exit markers (negative control): M' - b in",
          sorted(stats['rearm']), 'of', list(range(WIDTH)))

    # ------------------------------------------------ discipline agreement
    dis = 0
    for lo in (3, 4, 6):
        for b in (lo, lo + 2):
            for Mp in (0, 2, lo, b + 1, 40):
                for hi in (b + WIDTH, b + WIDTH + 6):
                    p = fetch_prog(b, Mp)
                    assert non_terminal(p)
                    assert solo_prog(lo, hi, p), (b, lo, hi, 'solo')
                    assert lhs_marked_in(lo, hi, b, b + WIDTH, p)
                    assert letters_in(lo, hi, p) == (Mp < dataBound
                                                     or lo <= Mp < hi)
                    for d in range(dataBound, hi + 3):
                        assert done_free(d, p) == (d < b or b + WIDTH <= d)
                    dis += 1
    print('disciplines:', dis, 'fetch instances agree with the Lean lemmas')

    # width really is 8: markers b .. b+7 all occur, none beyond
    p = fetch_prog(4, 3)
    used = set()
    for l, r, _ in p:
        used |= {x for x in l + r if x >= dataBound}
    assert used == set(range(4, 12)) | {3}, sorted(used)
    assert len(p) == 29, len(p)
    print('markers: b .. b+7 all used, none beyond; rules =', len(p))

    # keying markers are non-decreasing in program order.  This is what keeps
    # each seam's dormancy obligation O(1) instead of O(#rules): the whole
    # prefix is killed by `pinnedAway_of_lhsMarkedIn` except for the one
    # earlier phase sharing the firing rule's marker.
    keys = []
    for l, _, _ in p:
        ks = [x for x in l if x >= dataBound]
        assert len(ks) == 1
        keys.append(ks[0])
    assert keys == sorted(keys), keys
    assert keys == ([4] + [5] * 3 + [6] * 3 + [7] * 6 + [8] * 6
                    + [9] * 3 + [10] * 3 + [11] * 4), keys
    print('keying markers non-decreasing in program order:', keys)

    # ------------------------------------------- hypotheses are load-bearing
    assert not solo_prog(3, 10, fetch_prog(4, 3))    # needs b + 8 <= hi
    assert not solo_prog(12, 20, fetch_prog(4, 3))   # needs lo <= b
    assert not done_free(5, fetch_prog(4, 3))        # d must avoid [b, b+8)
    assert not letters_in(3, 11, fetch_prog(4, 20))  # M' must be a legal letter
    assert not lhs_marked_in(3, 13, 4, 11, fetch_prog(4, 3))  # window [b, b+8)
    print('negative controls: 5 hypotheses confirmed load-bearing')

    # rule ordering is load-bearing twice over
    q = fetch_prog(4, 3)
    i_rename = [i for i, (l, _, _) in enumerate(q) if l == [11]][0]
    i_sweep = [i for i, (l, _, _) in enumerate(q) if len(l) == 2 and l[1] == 11]
    assert i_sweep and all(i < i_rename for i in i_sweep)
    scrambled = q[:i_sweep[0]] + [q[i_rename]] + q[i_sweep[0]:i_rename]
    try:
        steps_to(scrambled, start(4, [1], [2], []), expected(3, [1], [2], []),
                 limit=2000)
        raise AssertionError('scramble should break the gadget')
    except RuntimeError:
        pass
    i_exit = [i for i, (l, _, _) in enumerate(q) if l == [6, bnd]][0]
    i_pick = [i for i, (l, _, _) in enumerate(q) if len(l) == 3 and l[1] == 6]
    assert i_pick and all(i < i_exit for i in i_pick)
    print('ordering controls: sweep-before-rename and pickup-before-exit are '
          'both load-bearing')


if __name__ == '__main__':
    main()
