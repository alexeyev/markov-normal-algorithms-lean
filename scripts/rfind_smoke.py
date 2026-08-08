"""Design smoke for the Detlovs `rfind` case (`Models/DetlovsRfind.lean`).

The program is precProg's SHAPE with different chains, over the state

    state = t :: k :: w      (t = f (k ::v w), the test value, at the head)

  prologue  (w) -> (f(0::w) :: 0 :: w)
  body      [Mt,stick]->[Md,bnd] (garbage-dec of t, open acc);
            (t' :: k :: w) -> (f(k+1::w) :: k+1 :: w); drop; back to Mt
  exit      [Mt,sep]->[Mx,bnd] (t = 0: pop, open acc); extract k; done

The test block f is built from the PROVEN prec machinery itself:
pred = prec(0, get 0), sub = prec(get 0, pred(get 1)), f(k,w0) = w0 - k,
so the smoke exercises prec-inside-rfind end to end.
"""
exec(open('prec_smoke.py').read().split("# ---------------------------------------------------------------- checks")[0])


def mk_pred(al):        # arity 1: x.rec 0 (fun y ih => y)
    return mk_prec(al, 0,
                   lambda a: mk_comp(a, [], mk_zero),
                   lambda a: mk_get(a, 0))


def mk_sub(al):         # arity 2: (x, a) |-> a - x
    return mk_prec(al, 1,
                   lambda a: mk_get(a, 0),
                   lambda a: mk_comp(a, [lambda b: mk_get(b, 1)], mk_pred))


def mk_rfind(al, n, f_ctor):
    """f arity n+1 (k :: w); rfind block arity n."""
    lo = al.take(2)
    pM = al.take(1)
    pro_ctors = ([lambda al, i=i: mk_get(al, i)
                  for i in reversed(range(n))]                     # w
                 + [lambda al: mk_comp(al,
                        [lambda a, i=i: mk_get(a, i)
                         for i in reversed(range(n))]
                        + [lambda a: mk_comp(a, [], mk_zero)],
                        f_ctor)]                                    # t0
                 )
    # note component order of the state (t :: k :: w): reversed build order
    # is [w..., k0, t0]; k0 = const 0
    pro_ctors = ([lambda al, i=i: mk_get(al, i)
                  for i in reversed(range(n))]
                 + [lambda al: mk_comp(al, [], mk_zero)]            # k0
                 + [lambda al: mk_comp(al,
                        [lambda a, i=i: mk_get(a, i)
                         for i in reversed(range(n))]
                        + [lambda a: mk_comp(a, [], mk_zero)],
                        f_ctor)])                                   # t0
    pro, pd = mk_chain(al, pM, pro_ctors)
    al.next = max(al.next, pd + 4)
    Mt = al.take(1)
    Md = al.take(1)
    body_ctors = ([lambda al, i=i: mk_get(al, 2 + i)
                   for i in reversed(range(n))]                     # w
                  + [lambda al: mk_comp(al, [lambda a: mk_get(a, 1)],
                                        mk_succ)]                   # k+1
                  + [lambda al: mk_comp(al,
                         [lambda a, i=i: mk_get(a, 2 + i)
                          for i in reversed(range(n))]
                         + [lambda a: mk_comp(a, [lambda b: mk_get(b, 1)],
                                              mk_succ)],
                         f_ctor)])                                  # t'
    body, bd = mk_chain(al, Md, body_ctors)
    al.next = max(al.next, bd + 4)
    Mx = al.take(1)
    xstage, xd = mk_chain(al, Mx, [lambda al: mk_get(al, 0)])
    al.next = max(al.next, xd + 4)
    prog = ([open_rule(lo, pM)] + pro + drop_prog(pd, Mt)
            + [([Mt, stick], [Md, bnd], False)] + body + drop_prog(bd, Mt)
            + [([Mt, sep], [Mx, bnd], False)] + xstage
            + drop_prog(xd, lo + 1))
    return (prog, lo, al.next)


def check(name, ok):
    print(('PASS ' if ok else 'FAIL ') + name)
    if not ok:
        raise SystemExit(1)


# sanity: the sub block itself
al = Alloc(5)
sub = mk_sub(al)
sp, slo, shi = sub
for (x, a, want) in [(0, 0, 0), (0, 3, 3), (2, 5, 3), (5, 2, 0), (3, 3, 0)]:
    got, stuck, steps = run(sp, cword(slo, [x, a], []), limit=500000)
    check('sub x=%d a=%d -> %d (%d steps)' % (x, a, want, steps),
          got == cword(slo + 1, [want], []) and stuck)

# rfind over f(k, w0) = w0 - k: least zero at k = w0
al = Alloc(5)
rf, rlo, rhi = mk_rfind(al, 1, mk_sub)
print('rfind block: %d rules, interval [%d, %d)' %
      (len(rf), rlo, rhi))
for (w0, want) in [(0, 0), (1, 1), (2, 2)]:
    got, stuck, steps = run(rf, cword(rlo, [w0], []), limit=2000000)
    check('rfind w0=%d -> %d (%d steps)' % (w0, want, steps),
          got == cword(rlo + 1, [want], []) and stuck)

# suffix survives
got, stuck, steps = run(rf, cword(rlo, [1], [rhi + 9]), limit=2000000)
check('rfind suffix preserved', got == cword(rlo + 1, [1], [rhi + 9]))
print('all green')
