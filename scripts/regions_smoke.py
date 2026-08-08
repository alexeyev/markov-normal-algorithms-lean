"""Independent cross-check of the region gadgets (`Models/DetlovsRegions.lean`).

`ComputabilityEquivalence/Models/DetlovsRegions.lean` proves

    join_reaches : Reaches Q (b :: enc l1 ++ bnd :: (enc l2 ++ R))
                             (M' :: enc (l1 ++ l2) ++ R)
    drop_reaches : Reaches Q (b :: enc l1 ++ bnd :: (enc l2 ++ bnd :: R))
                             (M' :: enc l1 ++ bnd :: R)

for `Q = P ++ gadget b M' ++ S` under `dataBound <= lo <= b`, `b + 3 <= hi`
(resp. `b + 4 <= hi`), `LhsMarkedIn lo hi lo b P` and `Inert lo hi R`.

This script re-implements the Markov semantics of `Models/Markov.lean` from
scratch and sweeps those statements over many bases, region contents, frames
and adversarial prefixes.  It shares no code with the Lean development, so it
is a check on the *statements*, not only on the proofs.

`Reaches Q u v` is a chain of non-halting steps, so the embedded claim is
checked as trace-prefix equality: running `Q` from the start word must
reproduce the standalone gadget's trace step for step, up to the target.
That is stronger than comparing endpoints and is exactly what the dormancy
lemmas assert.
"""

from itertools import product

stick, sep, bnd, dataBound = 0, 1, 2, 3

# ---------------------------------------------------------------- semantics
# Mirrors Models/Markov.lean: first applicable rule in program order,
# leftmost occurrence, halt on a terminal rule or when nothing applies.


def rwfirst(lhs, rhs, w):
    n = len(lhs)
    for i in range(len(w) + 1):
        if w[i:i + n] == lhs:
            return w[:i] + rhs + w[i + n:]
    return None


def step(p, w):
    for lhs, rhs, term in p:
        z = rwfirst(lhs, rhs, w)
        if z is not None:
            return ('halt' if term else 'next', z)
    return ('halt', w)


def trace(p, w, limit=10000):
    """Words visited by consecutive non-halting steps, starting at `w`."""
    out = [w]
    for _ in range(limit):
        kind, z = step(p, w)
        if kind == 'halt':
            return out, (z == w)
        out.append(z)
        w = z
    raise RuntimeError('no halt within limit')


def applies(p, w):
    return any(rwfirst(lhs, rhs, w) is not None for lhs, rhs, _ in p)


# ------------------------------------------------------- the gadgets, again
# Transcribed from the Lean `def`s, independently of the Lean elaborator.


def travel(M, T):
    return [([M, a], [a, M], False) for a in T]


def travel_left(M, T):
    return [([a, M], [M, a], False) for a in T]


def erase(M, T):
    return [([M, a], [M], False) for a in T]


def join_prog(b, Mp):
    return ([([b], [bnd, b + 1], False)]
            + travel(b + 1, [stick, sep])
            + [([b + 1, bnd], [b + 2], False)]
            + travel_left(b + 2, [stick, sep])
            + [([bnd, b + 2], [Mp], False)])


def drop_prog(b, Mp):
    return ([([b], [bnd, b + 1], False)]
            + travel(b + 1, [stick, sep])
            + [([b + 1, bnd], [b + 2], False)]
            + erase(b + 2, [stick, sep])
            + [([b + 2, bnd], [b + 3, bnd], False)]
            + travel_left(b + 3, [stick, sep])
            + [([bnd, b + 3], [Mp], False)])


def enc(l):
    out = []
    for n in l:
        out += [stick] * n + [sep]
    return out


# -------------------------------------------------- the disciplines, again


def ctrl_of(lo, hi, w):
    return [x for x in w if lo <= x < hi]


def letters_in(lo, hi, p):
    ok = lambda x: x < dataBound or lo <= x < hi
    return all(all(ok(x) for x in l) and all(ok(x) for x in r) for l, r, _ in p)


def solo_prog(lo, hi, p):
    return all(len(ctrl_of(lo, hi, l)) == 1 and len(ctrl_of(lo, hi, r)) <= 1
               for l, r, _ in p)


def done_free(d, p):
    return all(d not in l for l, _, _ in p)


def non_terminal(p):
    return all(t is False for _, _, t in p)


def lhs_marked_in(lo, hi, a, c, p):
    return all(any(lo <= x < hi and a <= x < c for x in l) for l, _, _ in p)


def inert(lo, hi, w):
    return all(x < lo or hi <= x for x in w)


# ------------------------------------------------------- adversarial prefix


def prefixes(lo, b):
    """Programs `P` satisfying `LhsMarkedIn lo hi lo b P`, chosen to fire on
    anything they legally can: every control letter of `[lo, b)` paired with
    every letter the gadget ever puts on the tape."""
    if lo >= b:
        return [[]]                      # the window is empty: only `P = []`
    ps = [[]]
    neighbours = [stick, sep, bnd, b, b + 1, b + 2, b + 3, b + 4]
    for c in range(lo, b):
        rules = [([c], [c, c], False)]
        rules += [([c, y], [y], False) for y in neighbours]
        rules += [([y, c], [y], False) for y in neighbours]
        ps.append(rules)
    # one prefix holding every such rule at once
    allrules = []
    for c in range(lo, b):
        allrules += [([c], [c, c], False)]
        allrules += [([c, y], [y], False) for y in neighbours]
        allrules += [([y, c], [y], False) for y in neighbours]
    ps.append(allrules)
    return ps


SUFFIXES = [[], [([stick], [sep], False)], [([bnd, bnd], [], True)],
            [([], [stick], False)]]


# ------------------------------------------------------------------- sweeps

def check(kind, b, Mp, l1, l2, R, lo, hi, stats, deep):
    if kind == 'join':
        prog = join_prog(b, Mp)
        start = [b] + enc(l1) + [bnd] + enc(l2) + R
        target = [Mp] + enc(l1 + l2) + R
        width = 3
    else:
        prog = drop_prog(b, Mp)
        start = [b] + enc(l1) + [bnd] + enc(l2) + [bnd] + R
        target = [Mp] + enc(l1) + [bnd] + R
        width = 4

    # hypotheses of the Lean theorem
    assert dataBound <= lo <= b and b + width <= hi
    assert inert(lo, hi, R)

    tr, _ = trace(prog, start)
    assert target in tr, (kind, b, Mp, l1, l2, R, tr[-1], target)
    n = tr.index(target)
    stats['runs'] += 1
    stats['steps'] += n

    # the gadget must not wander past the target on its own
    assert tr[n] == target
    if Mp < b or Mp >= b + width:
        assert n == len(tr) - 1, (kind, 'overshoot', b, Mp, l1, l2, R)

    if not deep:
        return

    for P in prefixes(lo, b):
        assert lhs_marked_in(lo, hi, lo, b, P)
        for S in SUFFIXES:
            Q = P + prog + S
            w = start
            for i in range(n):
                # dormancy: nothing in P may fire before the target is reached
                assert not applies(P, w), (kind, 'prefix fired', b, w, i)
                kind2, z = step(Q, w)
                assert kind2 == 'next', (kind, 'Q halted', b, w, i)
                assert z == tr[i + 1], (kind, 'Q diverged', b, w, i, z, tr[i + 1])
                w = z
            assert w == target
            stats['embeddings'] += 1


def main():
    # encList_append, the identity the whole `join` design rests on
    ident = 0
    for n1 in range(4):
        for n2 in range(4):
            for l1 in product(range(4), repeat=n1):
                for l2 in product(range(4), repeat=n2):
                    assert enc(list(l1) + list(l2)) == enc(list(l1)) + enc(list(l2))
                    ident += 1
    print('encList_append:', ident, 'list pairs OK')

    stats = {'runs': 0, 'steps': 0, 'embeddings': 0}
    lists = [[], [0], [1], [2], [0, 0], [3, 1], [1, 0, 2], [2, 2, 2, 0]]
    # the embedded/dormancy check is quadratically more work, so it runs on a
    # representative slice rather than the whole grid
    deep_lists = ([], [1, 0, 2])
    for kind, width in (('join', 3), ('drop', 4)):
        for lo in (3, 4, 6):
            for b in (lo, lo + 1, lo + 3):
                for hi in (b + width, b + width + 5):
                    frames = [[], [bnd], [stick, sep, bnd], [hi, hi + 2],
                              [bnd, hi + 1, stick], [lo - 1]]
                    for Mp in (0, dataBound - 1, lo, b, b + 1, b + width,
                               hi, hi + 7):
                        for l1 in lists:
                            for l2 in lists:
                                for R in frames:
                                    if not inert(lo, hi, R):
                                        continue
                                    deep = (l1 in deep_lists
                                            and l2 in deep_lists
                                            and R in ([], [bnd, hi + 1, stick]))
                                    check(kind, b, Mp, l1, l2, R, lo, hi,
                                          stats, deep)
    print('gadget traces:', stats['runs'], 'configurations,',
          stats['steps'], 'rewriting steps')
    print('embedded traces:', stats['embeddings'],
          'prefix/suffix embeddings, all dormant')

    # ------------------------------------------------ discipline agreement
    dis = 0
    for lo in (3, 4, 6):
        for b in (lo, lo + 2):
            for Mp in (0, 2, lo, b + 1, 40):
                for hi in (b + 3, b + 9):
                    p = join_prog(b, Mp)
                    assert non_terminal(p)
                    assert solo_prog(lo, hi, p)
                    assert lhs_marked_in(lo, hi, b, b + 3, p)
                    assert letters_in(lo, hi, p) == (Mp < dataBound
                                                     or lo <= Mp < hi)
                    for d in range(dataBound, hi + 3):
                        assert done_free(d, p) == (d < b or b + 3 <= d)
                    dis += 1
                for hi in (b + 4, b + 9):
                    p = drop_prog(b, Mp)
                    assert non_terminal(p)
                    assert solo_prog(lo, hi, p)
                    assert lhs_marked_in(lo, hi, b, b + 4, p)
                    assert letters_in(lo, hi, p) == (Mp < dataBound
                                                     or lo <= Mp < hi)
                    for d in range(dataBound, hi + 3):
                        assert done_free(d, p) == (d < b or b + 4 <= d)
                    dis += 1
    print('disciplines:', dis, 'gadget instances agree with the Lean lemmas')

    # ------------------------------------------- hypotheses are load-bearing
    assert not solo_prog(3, 6, join_prog(4, 3))     # needs b + 3 <= hi
    assert not solo_prog(6, 9, join_prog(4, 3))     # needs lo <= b
    assert not solo_prog(3, 7, drop_prog(4, 3))     # needs b + 4 <= hi
    assert not done_free(5, join_prog(4, 3))        # d must avoid [b, b+3)
    assert not done_free(7, drop_prog(4, 3))        # d must avoid [b, b+4)
    assert not letters_in(3, 8, join_prog(4, 20))   # M' must be a legal letter
    assert not lhs_marked_in(3, 9, 4, 7, drop_prog(4, 3))  # window is [b, b+4)
    print('negative controls: 7 hypotheses confirmed load-bearing')

    # -------------------- the exit marker may land in the prefix's window
    # Neither theorem constrains `M'`, so it may lie in `[lo, b)` -- exactly
    # where `LhsMarkedIn lo hi lo b P` lets `P` be keyed.  The run still
    # reaches the target, and `P` really does fire there, so dormancy at the
    # target is *not* available and must not be assumed: the Lean proof
    # argues phase by phase on the marker each phase carries rather than
    # lifting the whole run through `reaches_append_right_of_inert`.
    lo, b, Mp, hi = 3, 5, 3, 12
    assert lo <= Mp < b                       # M' sits inside the P window
    P = [([Mp, stick], [Mp], False)]
    assert lhs_marked_in(lo, hi, lo, b, P)
    fired_at_target = 0
    for kind, width in (('join', 3), ('drop', 4)):
        prog = join_prog(b, Mp) if kind == 'join' else drop_prog(b, Mp)
        if kind == 'join':
            start = [b] + enc([2, 0]) + [bnd] + enc([1])
            target = [Mp] + enc([2, 0] + [1])
        else:
            start = [b] + enc([2, 0]) + [bnd] + enc([1, 1]) + [bnd]
            target = [Mp] + enc([2, 0]) + [bnd]
        tr, _ = trace(prog, start)
        assert target in tr, (kind, 'target not reached', tr[-1], target)
        n = tr.index(target)
        w = start
        for i in range(n):
            assert not applies(P, w), (kind, 'prefix fired early', i, w)
            k, z = step(P + prog, w)
            assert k == 'next' and z == tr[i + 1], (kind, 'diverged', i)
            w = z
        assert w == target
        # ...and at the target the prefix is live, which is the whole point
        assert applies(P, target), (kind, 'expected P to fire at target')
        fired_at_target += 1
    assert fired_at_target == 2
    print('exit-marker window: 2 gadgets reach the target with the prefix '
          'dormant throughout and live at the target')

    # rule counts quoted in the docstrings
    assert len(join_prog(4, 3)) == 7
    assert len(drop_prog(4, 3)) == 10
    print('rule counts: join 7, drop 10 OK')


if __name__ == '__main__':
    main()
