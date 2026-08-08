"""Independent cross-check of the reflection lemmas (`Models/DetlovsReflect.lean`).

`ComputabilityEquivalence/Models/DetlovsReflect.lean` proves, for
`Q = P ++ prog ++ S` with an outer control interval `[lo, hi)` and an inner
one `[lo', hi')`:

    step_reflect            : no P-rule and no S-rule applies to w
                              -> step Q w = step prog w
    reaches_reflect_nested  : KeyedOutside lo hi lo' hi' P, likewise S,
                              LettersIn lo' hi' prog, Confined lo hi lo' hi' u
                              -> Reaches Q u v -> Reaches prog u v
    reaches_embed_nested    : same hypotheses (P only)
                              -> Reaches prog u v -> Reaches Q u v
    not_applies_reflect     : ¬ Applies Q w -> ¬ Applies prog w
    reaches_stuck_forward   : Reaches p u x, Reaches p u w, w stuck
                              -> Reaches p x w
    exists_stuck_nested     : KeyedOutside lo hi lo' hi' P (S ARBITRARY),
                              LettersIn lo' hi' prog, Confined lo hi lo' hi' u,
                              Reaches Q u v, ¬ Applies Q v
                              -> ∃ x, Reaches prog u x ∧ ¬ Applies prog x

This script re-implements the Markov semantics of `Models/Markov.lean` from
scratch — it shares no code with the Lean development — and sweeps those
statements over randomly generated programs and words.  Because `Reaches` is
a chain of non-halting steps, the two multi-step claims are checked as full
*trace equality* between `Q` run from `u` and `prog` run from `u`: that is
strictly stronger than the reachability statements, since it says every word
either run visits is visited by the other, in the same order.

Every hypothesis is also removed one at a time and the resulting statement is
required to fail on at least one generated instance, so none of them is
decorative.
"""

import random

# ------------------------------------------------------------- the arena
# Data letters 0,1,2; outer control interval [3, 12); inner [6, 9); the
# letter 20 stands for a frame letter from beyond the outer interval.

DATA = [0, 1, 2]
LO, HI = 3, 12
LOI, HII = 6, 9
BELOW = [3, 4, 5]           # outer markers below the inner block
ABOVE = [9, 10, 11]         # outer markers above the inner block
INNER = [6, 7, 8]           # the inner block's own markers
FAR = [20]                  # frame letters outside [LO, HI) entirely
dataBound = 3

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


def applies(p, w):
    return any(rwfirst(lhs, rhs, w) is not None for lhs, rhs, _ in p)


def trace(p, w, limit=400):
    """Words visited by consecutive non-halting steps, starting at `w`.

    Returns `(words, halted)`; `halted` is False if the limit was hit."""
    out = [w]
    for _ in range(limit):
        kind, z = step(p, w)
        if kind == 'halt':
            return out, True
        out.append(z)
        w = z
    return out, False


def cycles(p, w, limit=400):
    """True on a *witnessed* cycle, so this is a proof of divergence and not
    a fuel heuristic: the machine is deterministic, so a repeated word means
    the run from `w` never halts."""
    seen = {tuple(w)}
    for _ in range(limit):
        kind, z = step(p, w)
        if kind == 'halt':
            return False
        if tuple(z) in seen:
            return True
        seen.add(tuple(z))
        w = z
    return False


# ------------------------------------------------------------- predicates
# Transcribed from the Lean `def`s.


STICK, SEP, BND = 0, 1, 2


def enc_list(l):
    """`Markov.encList stick sep`, with the development's stick/sep."""
    out = []
    for n in l:
        out += [STICK] * n + [SEP]
    return out


def cword(m, l, suffix):
    """`Detlovs.cword`."""
    return [m] + enc_list(l) + [BND] + suffix


def frame_ok(lo, hi, s):
    """`Detlovs.FrameOK`: no letter of the frame lies in `[lo, hi)`."""
    return all(x < lo or hi <= x for x in s)


def confined(lo, hi, lo2, hi2, w):
    return all(lo2 <= x < hi2 for x in w if lo <= x < hi)


def keyed_outside(lo, hi, lo2, hi2, p):
    return all(any(lo <= x < hi and not (lo2 <= x < hi2) for x in lhs)
               for lhs, _, _ in p)


def letters_in(lo, hi, p):
    return all(all(x < dataBound or (lo <= x < hi) for x in lhs + rhs)
               for lhs, rhs, _ in p)


# ------------------------------------------------------------- generators


def word(rng, pool, lo=0, hi=5):
    return [rng.choice(pool) for _ in range(rng.randint(lo, hi))]


def rule(rng, lhs_pool, rhs_pool, must=None):
    """A non-terminal rule; `must` forces a letter into the left side."""
    lhs = word(rng, lhs_pool, 1, 3)
    if must is not None:
        lhs[rng.randrange(len(lhs))] = rng.choice(must)
    rhs = word(rng, rhs_pool, 0, 3)
    return (lhs, rhs, False)


def gen_prog(rng):
    """A block confined to the inner interval: `LettersIn LOI HII`."""
    pool = DATA + INNER
    return [rule(rng, pool, pool) for _ in range(rng.randint(1, 3))]


def gen_outside(rng):
    """A stage keyed on an outer marker beyond the inner interval."""
    pool = DATA + BELOW + ABOVE + INNER
    return [rule(rng, pool, DATA + BELOW + ABOVE + INNER, must=BELOW + ABOVE)
            for _ in range(rng.randint(1, 3))]


def gen_any_prog(rng):
    """A completely unconstrained program — in particular free to be keyed on
    data letters or on the *inner* block's own markers, the shape a stage's
    relay rule has.  `exists_stuck_reflect` puts no hypothesis on `S`."""
    pool = DATA + BELOW + INNER + ABOVE + FAR
    return [rule(rng, pool, pool) for _ in range(rng.randint(1, 3))]


def gen_confined_word(rng):
    return word(rng, DATA + INNER + FAR, 1, 6)


def gen_any_word(rng):
    return word(rng, DATA + INNER + BELOW + ABOVE + FAR, 1, 6)


# ------------------------------------------------------------- the sweep

def main():
    rng = random.Random(20260719)

    N = 40000
    n_step, n_trace, n_stuck, n_embed = 0, 0, 0, 0
    n_nontrivial = 0            # runs with at least one rewrite
    n_haltcase = 0              # step_reflect exercised at a stuck word

    for _ in range(N):
        prog = gen_prog(rng)
        P = gen_outside(rng)
        S = gen_outside(rng)
        Q = P + prog + S
        u = gen_confined_word(rng)

        assert letters_in(LOI, HII, prog)
        assert keyed_outside(LO, HI, LOI, HII, P)
        assert keyed_outside(LO, HI, LOI, HII, S)
        assert confined(LO, HI, LOI, HII, u)

        # --- step_reflect, at the start word
        assert step(Q, u) == step(prog, u), (P, prog, S, u)
        n_step += 1
        if not applies(prog, u):
            n_haltcase += 1

        # --- reaches_reflect_nested / reaches_embed_nested, as trace equality
        tq, hq = trace(Q, u)
        tp, hp = trace(prog, u)
        assert (tq, hq) == (tp, hp), (P, prog, S, u)
        n_trace += 1
        n_embed += 1
        if len(tp) > 1:
            n_nontrivial += 1

        # confinement really is preserved along the run
        for w in tp:
            assert confined(LO, HI, LOI, HII, w)

        # --- not_applies_reflect
        for w in tq:
            if not applies(Q, w):
                assert not applies(prog, w)

        # --- reaches_stuck_forward: the stuck endpoint of the run out of `u`
        # is reachable from every word on that run.
        if hp:
            end = tp[-1]
            assert not applies(prog, end)
            for i, x in enumerate(tp):
                tx, hx = trace(prog, x)
                assert tx == tp[i:] and hx
                assert tx[-1] == end
            n_stuck += 1

    print(f"step_reflect            : {n_step} instances, "
          f"{n_haltcase} of them at a word where prog is stuck")
    print(f"reflect/embed traces    : {n_trace} runs matched step for step, "
          f"{n_nontrivial} with at least one rewrite")
    print(f"reaches_stuck_forward   : {n_stuck} halting runs, every word "
          f"re-based at the stuck endpoint")

    # --------------------------------------------------- negative controls
    # Each hypothesis is dropped in turn; a counterexample must appear.

    def drop_keyed_P():
        r = random.Random(1)
        for _ in range(200000):
            prog, S = gen_prog(r), gen_outside(r)
            Pbad = [rule(r, DATA + INNER, DATA + INNER)]   # no outer marker
            if keyed_outside(LO, HI, LOI, HII, Pbad):
                continue
            u = gen_confined_word(r)
            if step(Pbad + prog + S, u) != step(prog, u):
                return (Pbad, prog, S, u)
        return None

    def drop_keyed_S():
        r = random.Random(2)
        for _ in range(200000):
            prog, P = gen_prog(r), gen_outside(r)
            Sbad = [rule(r, DATA + INNER, DATA + INNER)]
            if keyed_outside(LO, HI, LOI, HII, Sbad):
                continue
            u = gen_confined_word(r)
            if step(P + prog + Sbad, u) != step(prog, u):
                return (P, prog, Sbad, u)
        return None

    def drop_confined():
        r = random.Random(3)
        for _ in range(200000):
            prog, P, S = gen_prog(r), gen_outside(r), gen_outside(r)
            u = gen_any_word(r)
            if confined(LO, HI, LOI, HII, u):
                continue
            if step(P + prog + S, u) != step(prog, u):
                return (P, prog, S, u)
        return None

    def drop_letters():
        """`prog` writing a foreign outer marker breaks confinement mid-run,
        and with it the multi-step statement — even though the first step is
        still faithful."""
        r = random.Random(4)
        for _ in range(200000):
            pool = DATA + INNER + BELOW + ABOVE
            progbad = [rule(r, DATA + INNER, pool) for _ in range(2)]
            if letters_in(LOI, HII, progbad):
                continue
            P, S = gen_outside(r), gen_outside(r)
            u = gen_confined_word(r)
            if trace(P + progbad + S, u) != trace(progbad, u):
                return (P, progbad, S, u)
        return None

    controls = [("KeyedOutside P", drop_keyed_P),
                ("KeyedOutside S", drop_keyed_S),
                ("Confined u", drop_confined),
                ("LettersIn prog", drop_letters)]
    found = 0
    for name, f in controls:
        cx = f()
        assert cx is not None, f"no counterexample for {name}"
        found += 1
    print(f"negative controls       : {found} of {len(controls)} hypotheses "
          f"confirmed load-bearing")

    # --------------------------------------------- exists_stuck_reflect
    #   KeyedOutside P, LettersIn prog, Confined u, and *nothing at all on S*
    #   -> a stuck union run gives a stuck word the block reaches.
    # Checked as: if the union's run out of `u` halts at a word no rule of
    # the union applies to, then the block's own run out of `u` halts too.
    # `S` is drawn from `gen_any_prog`, so it may be keyed on data or on the
    # block's own markers -- the relay shape `reaches_reflect` cannot handle.

    r = random.Random(20260721)
    n_free, n_relay, n_overrun, n_diverge = 0, 0, 0, 0
    for _ in range(40000):
        prog, P, S = gen_prog(r), gen_outside(r), gen_any_prog(r)
        u = gen_confined_word(r)
        Q = P + prog + S
        if not keyed_outside(LO, HI, LOI, HII, S):
            n_relay += 1                      # S out of reflect's reach
        tq, hq = trace(Q, u)
        if not hq:
            continue
        v = tq[-1]
        assert not applies(Q, v)              # no terminal rules anywhere
        tp, hp = trace(prog, u)
        assert hp, (P, prog, S, u)            # <- the lemma's conclusion
        assert not applies(prog, tp[-1])
        n_free += 1
        if tq[-1] != tp[-1]:
            n_overrun += 1                    # the union ran past the block
    assert n_relay > 0 and n_overrun > 0
    print(f"exists_stuck_reflect    : {n_free} stuck union runs, "
          f"{n_relay} with an S no reflect lemma admits, "
          f"{n_overrun} where the union ran past the block")

    # ...and the two hypotheses it *does* keep.  A counterexample needs a
    # block that never sticks, since the conclusion holds outright whenever
    # the block's own run terminates -- hence `cycles`.

    def stuck_drop(gen_P, gen_prog_, seed):
        r = random.Random(seed)
        for _ in range(400000):
            P, prog = gen_P(r), gen_prog_(r)
            S = gen_any_prog(r)
            u = gen_confined_word(r)
            if not cycles(prog, u):
                continue                      # block sticks: nothing to break
            tq, hq = trace(P + prog + S, u)
            if hq:                            # union sticks, block cannot
                return (P, prog, S, u, tq[-1])
        return None

    def gen_inside(r):
        """A prefix keyed on the block's own markers or on data: not
        `KeyedOutside`, so `P`-dormancy fails."""
        pool = DATA + INNER
        return [rule(r, pool, pool) for _ in range(r.randint(1, 2))]

    cx_P = stuck_drop(gen_inside, gen_prog, 11)
    assert cx_P is not None, "P-dormancy looks decorative"
    assert not keyed_outside(LO, HI, LOI, HII, cx_P[0])

    # The `LettersIn` control has to be built rather than searched for: it
    # needs a block that both cycles *and* steps out of its own interval on
    # the cycle, which random generation essentially never produces.  Here
    # the block runs [6] -> [7] -> [3] and the 3 is a foreign outer marker,
    # so confinement fails exactly there and the (KeyedOutside) prefix fires.
    progL = [([6], [7], False), ([7], [3], False), ([3], [6], False)]
    PL = [([3], [4], False)]
    uL = [6]
    assert not letters_in(LOI, HII, progL)      # writes 3, outside [6, 9)
    assert keyed_outside(LO, HI, LOI, HII, PL)  # ...unlike the prefix
    assert confined(LO, HI, LOI, HII, uL)
    assert cycles(progL, uL)                    # the block never sticks
    tl, hl = trace(PL + progL, uL)
    assert hl and tl == [[6], [7], [3], [4]]
    assert not applies(PL + progL, tl[-1])      # ...but the union does
    print(f"  ...its own hypotheses : union sticks at {cx_P[4]} with P firing, "
          f"and at {tl[-1]} with the block off its interval, "
          f"both while the block cycles")

    # ------------------------------------------------- frame bookkeeping
    #   frameOK_mono    : lo <= lo', hi' <= hi, FrameOK lo hi s
    #                     -> FrameOK lo' hi' s
    #   frameOK_encList : dataBound <= lo, FrameOK lo hi s
    #                     -> FrameOK lo hi (encList stick sep l ++ bnd :: s)
    # These are what keeps a callee's frame legal after the stage word has
    # parked an accumulator and an argument tuple in front of it.

    r = random.Random(20260720)
    n_mono, n_enc, n_nest = 0, 0, 0
    mono_wrong_way, enc_no_hd = 0, 0
    for _ in range(20000):
        lo = r.randint(0, 30)
        hi = lo + r.randint(0, 30)
        lo2 = r.randint(lo, hi)          # lo <= lo2 <= hi2 <= hi, so the
        hi2 = r.randint(lo2, hi)         # inner interval nests in the outer
        s = word(r, list(range(0, 40)), 0, 8)

        if frame_ok(lo, hi, s):
            assert frame_ok(lo2, hi2, s)          # frameOK_mono
            n_mono += 1
        elif frame_ok(lo2, hi2, s):
            mono_wrong_way += 1                   # and not conversely

        l = [r.randint(0, 3) for _ in range(r.randint(0, 3))]
        pushed = enc_list(l) + [BND] + s
        if frame_ok(lo, hi, s) and dataBound <= lo:
            assert frame_ok(lo, hi, pushed)       # frameOK_encList
            n_enc += 1
            # ...and it composes, which is how nested stage words stay legal
            l2 = [r.randint(0, 3) for _ in range(r.randint(0, 3))]
            assert frame_ok(lo, hi, enc_list(l2) + [BND] + pushed)
            n_nest += 1
            # `confined_cword`: the marker is the only letter that can
            # matter — data is below `dataBound <= lo`, the frame avoids
            # `[lo, hi)` outright.
            expected = (not (lo <= lo2 < hi)) or (lo2 < hi2)
            assert confined(lo, hi, lo2, hi2, cword(lo2, l, s)) == expected
        elif frame_ok(lo, hi, s) and not frame_ok(lo, hi, pushed):
            enc_no_hd += 1                        # dataBound <= lo needed

    assert mono_wrong_way > 0, "frameOK_mono looks reversible"
    assert enc_no_hd > 0, "frameOK_encList's dataBound bound looks decorative"
    print(f"frameOK_mono            : {n_mono} shrinks, {mono_wrong_way} "
          f"instances where the converse fails")
    print(f"frameOK_encList         : {n_enc} pushes, {n_nest} nested twice, "
          f"{enc_no_hd} instances needing dataBound <= lo")

    # ------------------------------------------------ the Lean numerals
    # The concrete instance audited in DetlovsReflect.lean.

    prog = [([10, 0], [0, 10], False), ([10, 2], [11, 2], False)]
    P = [([5], [6], False), ([6, 0], [0, 6], False)]
    S = [([15, 0], [0, 15], False), ([15, 2], [16], False)]
    Q = P + prog + S
    u = [10, 0, 0, 2, 25]
    tq, _ = trace(Q, u)
    tp, _ = trace(prog, u)
    assert tq == tp
    assert letters_in(10, 13, prog)
    assert keyed_outside(3, 20, 10, 13, P)
    assert keyed_outside(3, 20, 10, 13, S)
    assert confined(3, 20, 10, 13, u)
    print(f"Lean numerals           : trace = {tp}")
    print(f"                          stuck at {tp[-1]}, "
          f"applies(Q) = {applies(Q, tp[-1])}, "
          f"applies(prog) = {applies(prog, tp[-1])}")

    # the two words the Lean file pins with `rfl`
    print(f"                          step Q u        = {step(Q, u)}")
    print(f"                          step prog u     = {step(prog, u)}")
    print(f"                          step Q end      = {step(Q, tp[-1])}")

    # foreign-marker control: with 5 present, P hijacks the step
    bad = [10, 5, 0, 2, 25]
    assert not confined(3, 20, 10, 13, bad)
    print(f"                          step Q {bad} = {step(Q, bad)}")
    print(f"                          step prog {bad} = {step(prog, bad)}")
    assert step(Q, bad) != step(prog, bad)

    # --------------------------------- the frame numerals pinned in Lean
    frame = [0, 1, 2, 45]
    assert frame_ok(3, 40, frame)
    assert frame_ok(20, 30, frame)                  # frameOK_mono 3<=20, 30<=40
    assert not frame_ok(3, 40, [0, 1, 2, 35])       # 35 is a live outer marker
    assert frame_ok(20, 30, [0, 1, 2, 35])          # ...but not an inner one

    assert enc_list([1, 0]) == [0, 1, 1]
    assert enc_list([2]) == [0, 0, 1]
    one = enc_list([1, 0]) + [BND] + frame
    assert one == [0, 1, 1, 2, 0, 1, 2, 45]
    assert frame_ok(3, 40, one)
    two = enc_list([2]) + [BND] + one
    assert two == [0, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 45]
    assert frame_ok(3, 40, two)
    assert cword(20, [1, 0], frame) == [20] + one
    print(f"                          cword 20 [1,0] {frame} = "
          f"{cword(20, [1, 0], frame)}")

    # the `dataBound <= lo` side condition of frameOK_encList is real: at
    # lo = 1 the frame is legal but the pushed encoding is not, because the
    # separator `1` is itself in [1, 40).
    assert frame_ok(1, 40, [45])
    assert enc_list([1]) + [BND] + [45] == [0, 1, 2, 45]
    assert not frame_ok(1, 40, enc_list([1]) + [BND] + [45])
    print("                          frame numerals verified")

    # ------------------------- the exists_stuck_reflect numerals in Lean
    # The relay: keyed on the callee's own done marker 11, so it is inside
    # [10, 13) and no reflection lemma with an `S` hypothesis admits it.

    def run(fuel, p, w):
        """`Markov.run`, fuel-first."""
        for _ in range(fuel):
            kind, z = step(p, w)
            if kind == 'halt':
                return z
            w = z
        return None

    relay = [([11], [17], False)]
    assert not keyed_outside(3, 20, 10, 13, relay)
    Qr = P + prog + relay
    tr, hr = trace(Qr, u)
    assert tr == [[10, 0, 0, 2, 25], [0, 10, 0, 2, 25], [0, 0, 10, 2, 25],
                  [0, 0, 11, 2, 25], [0, 0, 17, 2, 25]] and hr
    assert run(5, Qr, u) == [0, 0, 17, 2, 25]
    assert run(4, Qr, u) is None
    assert not applies(Qr, [0, 0, 17, 2, 25])
    # the union's endpoint is off the block's run, so reaches_reflect's
    # conclusion is false here -- and the block is stuck there too, which is
    # what the Lean proof of that negative uses.
    assert [0, 0, 17, 2, 25] not in tp
    assert step(prog, [0, 0, 17, 2, 25]) == ('halt', [0, 0, 17, 2, 25])
    assert tp[-1] == [0, 0, 11, 2, 25] and not applies(prog, tp[-1])
    print(f"                          relay union trace = {tr}")

    # the prefix control: a block that never sticks, and a prefix keyed
    # inside its interval that makes the union stick at once.
    bounce = [([10], [11], False), ([11], [10], False)]
    prein = [([10], [1], False)]
    assert letters_in(10, 13, bounce)
    assert confined(3, 20, 10, 13, [10])
    assert not keyed_outside(3, 20, 10, 13, prein)
    assert cycles(bounce, [10])
    assert step(bounce, [10]) == ('next', [11])
    assert step(bounce, [11]) == ('next', [10])
    assert run(2, prein + bounce + S, [10]) == [1]
    assert run(1, prein + bounce + S, [10]) is None
    assert step(prein + bounce + S, [1]) == ('halt', [1])

    # the LettersIn control at the Lean numerals: the block cycles through
    # the foreign outer marker 5, which is where confinement fails and the
    # (KeyedOutside) prefix rPre takes over.
    cyclebad = [([10], [11], False), ([11], [5], False), ([5], [10], False)]
    assert not letters_in(10, 13, cyclebad)
    assert keyed_outside(3, 20, 10, 13, P)
    assert confined(3, 20, 10, 13, [10]) and not confined(3, 20, 10, 13, [5])
    assert cycles(cyclebad, [10])
    for w, z in (([10], [11]), ([11], [5]), ([5], [10])):
        assert step(cyclebad, w) == ('next', z)
    tc, hc = trace(P + cyclebad + S, [10])
    assert hc and tc == [[10], [11], [5], [6]]
    assert run(4, P + cyclebad + S, [10]) == [6]
    assert run(3, P + cyclebad + S, [10]) is None
    assert step(P + cyclebad + S, [6]) == ('halt', [6])
    print("                          relay + bounce + cycle numerals verified")


if __name__ == '__main__':
    main()
