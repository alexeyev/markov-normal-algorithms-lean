"""Design smoke for the Detlovs `prec` case (`Models/DetlovsPrec.lean`).

The design: `prec f g` is compiled as a LOOP whose body is a stage CHAIN
(the 4d machinery), over a single state region

    state = j :: k :: IH :: w      (j = remaining, k = done count)

with three phases sharing the loop-head marker `Mt`:

  prologue  openRule lo pM :: stages[(x::w) -> (x :: 0 :: f(w) :: w)]
              ++ dropProg pd Mt
  body      [Mt,stick] -> [Md,bnd]        (dec j AND open accumulator)
            stages[(j'::k::IH::w) -> (j' :: k+1 :: g(k,IH,w) :: w)]
              ++ dropProg bd Mt           (back-jump = drop's exit marker)
  exit      [Mt,sep] -> [Mx,bnd]          (pop the zero AND open accumulator)
            stage[get 1] ++ dropProg xd (lo+1)

Every stage callee is itself a compProg composite (get / succ-after-get /
const-0 / g-after-gets), so this smoke also exercises comp-inside-prec
nesting.  Semantics re-implemented from scratch; shares no code with Lean.
"""

stick, sep, bnd, dataBound = 0, 1, 2, 3


def rwfirst(lhs, rhs, w):
    n = len(lhs)
    for i in range(len(w) + 1):
        if w[i:i + n] == lhs:
            return w[:i] + rhs + w[i + n:]
    return None


def step(p, w):
    present = set(w)
    for lhs, rhs, term in p:
        if not all(x in present for x in lhs):
            continue
        z = rwfirst(lhs, rhs, w)
        if z is not None:
            return ('halt' if term else 'next', z)
    return ('halt', w)


def run(p, w, limit=200000):
    for i in range(limit):
        kind, z = step(p, w)
        if kind == 'halt':
            return z, (z == w), i
        w = z
    raise RuntimeError('no halt within limit')


def enc(l):
    out = []
    for n in l:
        out += [stick] * n + [sep]
    return out


def cword(M, l, suffix):
    return [M] + enc(l) + [bnd] + suffix


# ------------------------------------------------------------- gadgets
# Transcribed from the Lean defs (DetlovsRegions / DetlovsFetch / DetlovsComp).

def travel(M, T):
    return [([M, a], [a, M], False) for a in T]


def travel_left(M, T):
    return [([a, M], [M, a], False) for a in T]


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
            + [([b + 2, a], [b + 2], False) for a in [stick, sep]]
            + [([b + 2, bnd], [b + 3, bnd], False)]
            + travel_left(b + 3, [stick, sep])
            + [([bnd, b + 3], [Mp], False)])


def fetch_prog(b, Mp):
    # the 29 rules, verbatim from DetlovsFetch.lean:271-301
    return [
        ([b], [bnd, b + 1], False),
        ([b + 1, stick], [stick, b + 1], False),
        ([b + 1, sep], [sep, b + 1], False),
        ([b + 1, bnd], [bnd, bnd, b + 2], False),
        ([bnd, b + 2, stick], [stick, b + 3, stick, bnd], False),
        ([bnd, b + 2, sep], [sep, b + 3, sep, bnd], False),
        ([b + 2, bnd], [b + 7], False),
        ([stick, b + 3, stick], [b + 3, stick, stick], False),
        ([stick, b + 3, sep], [b + 3, sep, stick], False),
        ([sep, b + 3, stick], [b + 3, stick, sep], False),
        ([sep, b + 3, sep], [b + 3, sep, sep], False),
        ([bnd, b + 3, stick], [b + 4, stick, bnd], False),
        ([bnd, b + 3, sep], [b + 4, sep, bnd], False),
        ([stick, b + 4, stick], [b + 4, stick, stick], False),
        ([stick, b + 4, sep], [b + 4, sep, stick], False),
        ([sep, b + 4, stick], [b + 4, stick, sep], False),
        ([sep, b + 4, sep], [b + 4, sep, sep], False),
        ([bnd, b + 4, stick], [stick, bnd, b + 5], False),
        ([bnd, b + 4, sep], [sep, bnd, b + 5], False),
        ([b + 5, stick], [stick, b + 5], False),
        ([b + 5, sep], [sep, b + 5], False),
        ([b + 5, bnd], [bnd, b + 6], False),
        ([b + 6, stick], [stick, b + 6], False),
        ([b + 6, sep], [sep, b + 6], False),
        ([b + 6, bnd], [bnd, b + 2], False),
        ([stick, b + 7], [b + 7, stick], False),
        ([sep, b + 7], [b + 7, sep], False),
        ([bnd, b + 7], [b + 7, bnd], False),
        ([b + 7], [Mp], False),
    ]


def open_rule(lo, M):
    return ([lo], [M, bnd], False)


def relay(d, Mp):
    return ([d], [Mp], False)


# ------------------------------------------------------- block combinators
# A "block" is (prog, lo, hi): convention cword(lo, args, U) ->* cword(lo+1,
# [val], U).  The allocator hands out fresh control letters upward.

class Alloc:
    def __init__(self, start):
        self.next = start

    def take(self, w):
        a = self.next
        self.next += w
        return a


def mk_succ(al):
    a = al.take(2)
    return ([([a], [a + 1, stick], False)], a, a + 2)


def mk_zero(al):
    a = al.take(2)
    return ([([a], [a + 1, sep], False)], a, a + 2)


def mk_get(al, i):
    a = al.take(7)
    # getProg i relocated: markers 3..9 |-> a..a+6 (start a, done a+1)
    def m(x):
        return a + (x - 3) if 3 <= x < 10 else x
    raw = ([([3], [bnd] + [sep] * i + [6], False),
            ([sep, 6], [5], False),
            ([bnd, 6], [bnd, 7], False),
            ([5, stick], [5], False),
            ([5, sep], [6], False),
            ([7, stick], [stick, 7], False),
            ([7, sep], [sep, 8], False),
            ([8, stick], [8], False),
            ([8, sep], [8], False),
            ([8, bnd], [9, bnd], False),
            ([stick, 9], [9, stick], False),
            ([sep, 9], [9, sep], False),
            ([bnd, 9], [4], False)])
    return ([([m(x) for x in l], [m(x) for x in r], t) for l, r, t in raw],
            a, a + 7)


def mk_stage(al, b, blk):
    """One chain stage: entry marker b, callee block blk; returns (prog, m)."""
    prog, a, c = blk
    j = c
    m = c + 3
    assert b + 8 <= a
    return (fetch_prog(b, a) + prog + [relay(a + 1, j)] + join_prog(j, m)), m


def mk_chain(al, b, blk_ctors):
    """Stages for the callee constructors, in the given (run) order."""
    prog = []
    for ctor in blk_ctors:
        al.next = max(al.next, b + 8)      # exists_above (b + 8)
        blk = ctor(al)
        stage, b = mk_stage(al, b, blk)
        prog += stage
        al.next = max(al.next, b + 1)
    return prog, b


def mk_comp(al, callee_ctors_runorder, f_ctor):
    """compProg: callees run in the GIVEN order (reverse index order!)."""
    lo = al.take(2)
    M = al.take(1)
    body, d = mk_chain(al, M, callee_ctors_runorder)
    al.next = max(al.next, d + 4)
    fp, fa, fc = f_ctor(al)
    assert d + 4 <= fa
    prog = ([open_rule(lo, M)] + body + drop_prog(d, fa) + fp
            + [relay(fa + 1, lo + 1)])
    return (prog, lo, fc)


def mk_prec(al, n, f_ctor, g_ctor):
    """The prec block for callee arity n: f arity n, g arity n+2."""
    lo = al.take(2)
    pM = al.take(1)
    # prologue: (x :: w) -> state (x :: 0 :: f(w) :: w); stages in REVERSE
    # component order (the chain conses on the left).
    pro_ctors = ([lambda al, i=i: mk_get(al, 1 + i)
                  for i in reversed(range(n))]      # w components, last first
                 + [lambda al: mk_comp(al,
                        [lambda a, i=i: mk_get(a, 1 + i)
                         for i in reversed(range(n))],
                        f_ctor)]                     # IH0 = f (tail)
                 + [lambda al: mk_comp(al, [], mk_zero)]   # k0 = 0
                 + [lambda al: mk_get(al, 0)])       # j0 = x
    pro, pd = mk_chain(al, pM, pro_ctors)
    al.next = max(al.next, pd + 4)
    Mt = al.take(1)
    Md = al.take(1)
    # body: (j' :: k :: IH :: w) -> (j' :: k+1 :: g(k,IH,w) :: w)
    body_ctors = ([lambda al, i=i: mk_get(al, 3 + i)
                   for i in reversed(range(n))]     # w components
                  + [lambda al: mk_comp(al,
                         [lambda a, i=i: mk_get(a, 1 + i)
                          for i in reversed(range(n + 2))],
                         g_ctor)]                    # IH' = g (k, IH, w)
                  + [lambda al: mk_comp(al,
                         [lambda a: mk_get(a, 1)],
                         mk_succ)]                   # k+1 = succ (get 1)
                  + [lambda al: mk_get(al, 0)])      # j'
    body, bd = mk_chain(al, Md, body_ctors)
    al.next = max(al.next, bd + 4)
    Mx = al.take(1)
    # exit: (k :: IH :: w) -> IH
    xstage, xd = mk_chain(al, Mx, [lambda al: mk_get(al, 1)])
    al.next = max(al.next, xd + 4)
    hi = al.next
    prog = ([open_rule(lo, pM)] + pro + drop_prog(pd, Mt)
            + [([Mt, stick], [Md, bnd], False)] + body + drop_prog(bd, Mt)
            + [([Mt, sep], [Mx, bnd], False)] + xstage
            + drop_prog(xd, lo + 1))
    return (prog, lo, hi)


# ---------------------------------------------------------------- checks

def check(name, ok):
    print(('PASS ' if ok else 'FAIL ') + name)
    if not ok:
        raise SystemExit(1)


def run_block(blk, args, U):
    prog, lo, hi = blk
    w, stuck, steps = run(prog, cword(lo, args, U))
    return w, stuck, steps, cword(lo + 1, [None], U)  # target shape below


def prec_semantics(f, g, x, w):
    r = f(w)
    for k in range(x):
        r = g([k, r] + w)
    return r


# variant 1: f = succ (arity 1), g(k, IH, w0) = IH + 1  => x + w0 + 1
al = Alloc(5)
blk1 = mk_prec(al, 1,
               mk_succ,
               lambda a: mk_comp(a, [lambda b: mk_get(b, 1)], mk_succ))
prog1, lo1, hi1 = blk1
f1 = lambda w: w[0] + 1
g1 = lambda t: t[1] + 1

print('variant 1: %d rules, interval [%d, %d)' % (len(prog1), lo1, hi1))
for (x, w0, U) in [(0, 0, []), (0, 4, []), (1, 0, []), (3, 4, []),
                   (2, 5, [hi1 + 3]), (5, 1, [hi1 + 3, 0, 1])]:
    want = prec_semantics(f1, g1, x, [w0])
    got, stuck, steps = run(prog1, cword(lo1, [x, w0], U))
    ok = (got == cword(lo1 + 1, [want], U)) and stuck
    check('v1 x=%d w0=%d U=%s -> %d (%d steps)' % (x, w0, U, want, steps), ok)

# variant 2: f = succ, g(k, IH, w0) = k  (k-tracking: result x-1 for x>=1)
al = Alloc(5)
blk2 = mk_prec(al, 1,
               mk_succ,
               lambda a: mk_comp(a, [lambda b: mk_get(b, 0)],
                                 lambda b: mk_get(b, 0)))
# g-block above: comp (get 0 over arity 1) [get 0 over arity 3]
#   = fun t => get0 [t[0]] = t[0] = k
prog2, lo2, hi2 = blk2
g2 = lambda t: t[0]
print('variant 2: %d rules, interval [%d, %d)' % (len(prog2), lo2, hi2))
for (x, w0) in [(0, 4), (1, 4), (4, 7)]:
    want = prec_semantics(f1, g2, x, [w0])
    got, stuck, steps = run(prog2, cword(lo2, [x, w0], []))
    ok = (got == cword(lo2 + 1, [want], [])) and stuck
    check('v2 x=%d w0=%d -> %d (%d steps)' % (x, w0, want, steps), ok)

# variant 3: arity 2 tail (n = 2): f = get 0, g(k, IH, w0, w1) = IH + 1
#   => prec x (w0, w1) = w0 + x
al = Alloc(5)
blk3 = mk_prec(al, 2,
               lambda a: mk_get(a, 0),
               lambda a: mk_comp(a, [lambda b: mk_get(b, 1)], mk_succ))
prog3, lo3, hi3 = blk3
print('variant 3: %d rules, interval [%d, %d)' % (len(prog3), lo3, hi3))
for (x, w0, w1) in [(0, 3, 9), (2, 3, 9), (3, 0, 5)]:
    want = prec_semantics(lambda w: w[0], lambda t: t[1] + 1, x, [w0, w1])
    got, stuck, steps = run(prog3, cword(lo3, [x, w0, w1], []))
    ok = (got == cword(lo3 + 1, [want], [])) and stuck
    check('v3 x=%d w=(%d,%d) -> %d (%d steps)' % (x, w0, w1, want, steps), ok)

# embedded: adversarial prefix (keyed below lo? no—keyed in-interval but on
# markers absent from every word) and arbitrary suffix rules
P = [([lo1], [99, 99], True)]  # would fire on the START marker...
# ...so a legitimate embedding must key the prefix BELOW the block's words:
# use a rule on a marker that never occurs (the interval top).
P = [([hi1 + 1], [99 + hi1], True)]
S = [([lo1 + 1], [hi1 + 2], False)]  # a suffix rule keyed on the DONE marker!
got, stuck, steps = run(P + prog1 + S, cword(lo1, [3, 4], []))
# the suffix rule fires after the block finishes (its rhs must lie OUTSIDE
# [lo, hi) -- a letter inside the interval would wake the block's own rules)
check('v1 embedded, suffix seizes done marker',
      got == [hi1 + 2] + enc([8]) + [bnd])

# negative control: swap the body's last two stages (j-component computed
# before k+1-component) => the state vector is permuted, values wrong
al = Alloc(5)
lo = al.take(2)
pM = al.take(1)
pro_ctors = ([lambda al: mk_get(al, 1)]
             + [lambda al: mk_comp(al, [lambda a: mk_get(a, 1)], mk_succ)]
             + [lambda al: mk_comp(al, [], mk_zero)]
             + [lambda al: mk_get(al, 0)])
pro, pd = mk_chain(al, pM, pro_ctors)
al.next = max(al.next, pd + 4)
Mt = al.take(1)
Md = al.take(1)
body_ctors = ([lambda al: mk_get(al, 3)]
              + [lambda al: mk_comp(al,
                     [lambda a, i=i: mk_get(a, 1 + i)
                      for i in reversed(range(3))],
                     lambda a: mk_comp(a, [lambda b: mk_get(b, 1)], mk_succ))]
              + [lambda al: mk_get(al, 0)]                                # SWAPPED
              + [lambda al: mk_comp(al, [lambda a: mk_get(a, 1)], mk_succ)])  # SWAPPED
body, bd = mk_chain(al, Md, body_ctors)
al.next = max(al.next, bd + 4)
Mx = al.take(1)
xstage, xd = mk_chain(al, Mx, [lambda al: mk_get(al, 1)])
al.next = max(al.next, xd + 4)
bad = ([open_rule(lo, pM)] + pro + drop_prog(pd, Mt)
       + [([Mt, stick], [Md, bnd], False)] + body + drop_prog(bd, Mt)
       + [([Mt, sep], [Mx, bnd], False)] + xstage + drop_prog(xd, lo + 1))
try:
    got, stuck, steps = run(bad, cword(lo, [3, 4], []), limit=60000)
    wrong = got != cword(lo + 1, [prec_semantics(f1, g1, 3, [4])], [])
except RuntimeError:
    wrong = True   # diverges: the fake counter k+1 never empties
check('negative: swapped body stages give a WRONG answer', wrong)

print('all green')
