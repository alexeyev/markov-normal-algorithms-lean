"""Design smoke for the unary wrapper (`Models/DetlovsAssemble.lean`).

The wrapper turns a compiled block, which speaks the calling convention
`cword lo l suffix`, into a normal algorithm on bare unary words:

wrapProg lo hi prog =
  bootRule  [hi]->[lo,hi+1]     walkRule [hi+1,0]->[0,hi+1]
  frameRule [hi+1]->[1,2]
  ++ prog
  doneRule  [lo+1]->[hi+2]      sweepRule [hi+2,0]->[0,hi+2]
  haltRule  [hi+2,1,2]->[] TERMINAL
  seedRule  []->[hi]            (the bootstrap, LAST)

From replicate n stick: seed once, lo planted, the scout to the end,
sep/bnd written -> cword lo [n] [] -> the block -> done word -> exit
phase -> terminal halt on replicate (f n) stick.
"""
exec(open('prec_smoke.py').read().split("# ---------------------------------------------------------------- checks")[0])


def wrap(prog, lo, hi):
    boot = [([hi], [lo, hi + 1], False),
            ([hi + 1, 0], [0, hi + 1], False),
            ([hi + 1], [1, 2], False)]
    exit_ = [([lo + 1], [hi + 2], False),
             ([hi + 2, 0], [0, hi + 2], False),
             ([hi + 2, 1, 2], [], True),
             ([], [hi], False)]
    return boot + prog + exit_


def check(name, ok):
    print(('PASS ' if ok else 'FAIL ') + name)
    if not ok:
        raise SystemExit(1)


# the compiled block: succ (one rule, [3,5)), then a prec-based block
succ_blk = ([([3], [4, 0], False)], 3, 5)
Q = wrap(*succ_blk)
for n in [0, 1, 4]:
    got, stuck, steps = run(Q, [0] * n)
    check('succ wrapper n=%d -> %d sticks (%d steps, terminal=%s)'
          % (n, n + 1, steps, not stuck),
          got == [0] * (n + 1) and not stuck)

# a bigger block: pred via mk_prec (arity 1)
al = Alloc(5)
al2 = Alloc(5)
pred_blk = mk_prec(al, 0,
                   lambda a: mk_comp(a, [], mk_zero),
                   lambda a: mk_get(a, 0))
pp, plo, phi = pred_blk
Q2 = wrap(pp, plo, phi)
for (n, want) in [(0, 0), (1, 0), (3, 2)]:
    got, stuck, steps = run(Q2, [0] * n, limit=500000)
    check('pred wrapper n=%d -> %d sticks (%d steps)' % (n, want, steps),
          got == [0] * want and not stuck)

# divergence: a block that never sticks and never writes its done marker
# (spinner keyed on its own start marker)
spin = ([([3, 1], [3, 1], False), ([3], [0, 3], False)], 3, 5)
Qs = wrap(*spin)
w = [0, 0]
halted = False
for i in range(12000):
    kind, z = step(Qs, w)
    if kind == 'halt':
        halted = True
        break
    w = z
check('divergent block: no halt within 12000 steps', not halted)
print('all green')
