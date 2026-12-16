"""Replay a local proof on its own verifier case.

A word machine checks a proof row, including single steps of this very
word machine by reference to a fixed program ROM. Its input proof bank is
finite. This is a check of the diagonal construction, not a Turing-machine
time simulation or a proof search on the asymptotic torus.
"""

from itertools import chain, product
from random import Random

MASK = (1 << 32) - 1
COUNT, LENGTH = 8, 8
SIZE, END, OUT = 8, LENGTH - 1, 511
PARAM, CONST, ADD, SUB, MUL, EQ, LT, CURRENT, BANK, ROM = range(10)
TOP, BOT, WIRE = 0, 1, 2
TRIVIAL, ASSUME, STEP, CLASH, EXPLODE = range(5)
PROGRAM = []


def emit(op, a=0, b=0):
    j = len(PROGRAM)
    PROGRAM.append((op, a, b))
    return j


def const(x):
    return emit(CONST, x)


def eq(x, y):
    return emit(EQ, x, y)


def mul(x, y):
    return emit(MUL, x, y)


def add(x, y):
    return emit(ADD, x, y)


def sub(x, y):
    return emit(SUB, x, y)


def all_true(*args):
    z = args[0]
    for x in args[1:]:
        z = mul(z, x)
    return z


def compile_check():
    """Build the entire gate list before reading a single proof."""
    owner, case, here, last = (emit(PARAM, i) for i in range(4))
    zero, one, size = const(0), const(1), const(SIZE)
    cases, length = const(COUNT), const(LENGTH)
    base = mul(add(mul(owner, cases), case), add(last, one))

    def row(j):
        addr = mul(add(base, j), size)
        return [emit(CURRENT, add(addr, const(k))) for k in range(SIZE)]

    rule, p, q, kind, e, j, g, val = row(here)
    _, _, _, ka, ea, ja, ga, va = row(p)
    _, _, _, kb, eb, jb, gb, vb = row(q)
    prefix = emit(LT, p, here)
    pair = all_true(prefix, emit(LT, q, here))
    wire = const(WIRE)
    left = all_true(eq(ka, wire), eq(e, ea), eq(j, ja))
    right = all_true(eq(kb, wire), eq(e, eb), eq(j, jb))
    wire_ok = all_true(eq(kind, wire), emit(LT, e, cases),
                       emit(LT, j, length), emit(LT, g, const(OUT+1)))
    # A row referring to a computation of the old checker uses the
    # old program and bank, including when checking an enlarged proof.
    op, a, b = (emit(ROM, g, const(k)) for k in range(3))
    initials = [case, e, j, const(END)]
    init = sum_gates([mul(eq(a, const(i)), v) for i, v in enumerate(initials)])
    both = all_true(pair, left, right, eq(a, ga), eq(b, gb))
    first = all_true(prefix, left, eq(a, ga))
    # Operand resolution is purely syntactic. The values come from
    # earlier statements. Out-of-range memory accesses return zero.
    operations = (
        (one, init), (one, a), (both, add(va, vb)), (both, sub(va, vb)),
        (both, mul(va, vb)), (both, eq(va, vb)), (both, emit(LT, va, vb)),
        (first, emit(BANK, va)), (first, emit(BANK, va)),
        (both, emit(ROM, va, vb)),
    )
    step = sum_gates([all_true(eq(op, const(o)), guard, eq(val, expected))
                      for o, (guard, expected) in enumerate(operations)])
    clash = all_true(pair, left, right, eq(ga, gb), sub(one, eq(va, vb)))
    tests = (
        eq(kind, const(TOP)),
        all_true(wire_ok, eq(g, const(OUT)), eq(val, one)),
        all_true(wire_ok, step),
        all_true(eq(kind, const(BOT)), clash),
        all_true(prefix, eq(ka, const(BOT))),
    )
    legal = sum_gates([mul(eq(rule, const(r)), value) for r, value in enumerate(tests)])
    done = sub(one, mul(eq(here, last), sub(one, eq(kind, const(BOT)))))
    assert len(PROGRAM) <= OUT
    while len(PROGRAM) < OUT:
        const(0)
    assert mul(legal, done) == OUT


def sum_gates(items):
    z = items[0]
    for term in items[1:]:
        z = add(z, term)
    return z


def execute(params, current, fixed):
    w = []
    for op, x, y in PROGRAM:
        if op == PARAM:
            u = params[x]
        elif op == CONST:
            u = x
        else:
            a, b = w[x], w[y]
            if op == ADD:
                u = a + b
            elif op == SUB:
                u = a - b
            elif op == MUL:
                u = a * b
            elif op == EQ:
                u = int(a == b)
            elif op == LT:
                u = int(a < b)
            elif op == ROM:
                u = PROGRAM[a][b] if a <= OUT and b < 3 else 0
            else:
                assert op in (CURRENT, BANK)
                mem = current if op == CURRENT else fixed
                u = mem[a] if a < len(mem) else 0
        w.append(u & MASK)
    assert w[-1] in (0, 1)
    return w


def stmt(kind=TOP, e=0, j=0, g=0, val=0):
    return (kind, e, j, g, val)


def proof(rule, s, p=0, q=0):
    return (rule, p, q, *s)


PAD = proof(TRIVIAL, stmt())
FALSITY = stmt(BOT)
BLOCK = OUT + 4


def samples():
    rng = Random(161226)
    table = []
    for c, d in product(range(COUNT), repeat=2):
        rows = [PAD] * LENGTH
        if c == 1:
            # A real step, a failed step, then a locally legal clash.
            rows[0] = proof(STEP, stmt(WIRE, 0, 0, 0, d))
            rows[1] = proof(STEP, stmt(WIRE, 0, 0, 0, d ^ 1))
            rows[-1] = proof(CLASH, FALSITY, 0, 1)
        elif c == 2:
            rows[0] = proof(ASSUME, stmt(WIRE, 0, 0, OUT, 1))
            rows[-1] = proof(CLASH, FALSITY, 0, 0)
        elif c == 3:
            rows[0] = proof(EXPLODE, FALSITY, 0)
            rows[-1] = proof(EXPLODE, FALSITY, 0)
        elif c == 4:
            rows[3] = proof(STEP, stmt(WIRE, 1, 2, 2, 2))
        elif c == 5:
            rows[-1] = proof(ASSUME, stmt(WIRE, 7, END, OUT, 1))
        elif c == 6:
            rows[-1] = proof(CLASH, FALSITY, 1, 2)
        elif c == 7:
            rows = [tuple(rng.getrandbits(32) for _ in range(SIZE)) for _ in rows]
        table.extend(rows)
    return table


def finish(j):
    return (j + 1) * BLOCK - 1


def expand(old, rows, d):
    """Produce the actual enlarged proof using only the earlier rules."""
    enlarged = []
    faults = []
    for i in range(LENGTH):
        w = execute((d, d, i, END), old, old)
        rule, p, q, *items = rows[(d * COUNT + d) * LENGTH + i]
        if w[-1]:
            enlarged.extend([PAD] * (BLOCK-1))
            enlarged.append(proof(rule, items, finish(p) & MASK, finish(q) & MASK))
        else:
            faults.append(i)
            start = len(enlarged)
            for g, (_, x, y) in enumerate(PROGRAM):
                enlarged.append(proof(STEP, stmt(WIRE, d, i, g, w[g]), start+x, start+y))
            enlarged.append(proof(ASSUME, stmt(WIRE, d, i, OUT, 1)))
            enlarged.append(proof(CLASH, stmt(BOT, d, i), start+OUT, start+OUT+1))
            enlarged.append(proof(EXPLODE, FALSITY if i == END else items, finish(i)-1))
        assert len(enlarged) == finish(i)+1
    assert enlarged[-1][3] == BOT
    return enlarged, faults


def check_replay():
    rows = samples()
    old = list(chain.from_iterable(rows))
    verdicts = [[[execute((c, d, i, END), old, old)[-1] for i in range(LENGTH)]
                 for d in range(COUNT)] for c in range(COUNT)]
    assert all(not all(verdicts[c][c]) for c in range(COUNT))
    assert verdicts[1][1] == [1, 0, 1, 1, 1, 1, 1, 1]
    assert verdicts[3][3] == [0, 1, 1, 1, 1, 1, 1, 1]
    assert verdicts[5][5] == [1] * END + [0]
    proofs, faults = zip(*(expand(old, rows, d) for d in range(COUNT)))
    all_rows = list(chain.from_iterable(proofs))
    current = list(chain.from_iterable(all_rows))
    length = LENGTH * BLOCK
    final = length-1
    for d, i in product(range(COUNT), range(length)):
        assert execute((0, d, i, final), current, old)[-1], (d, i, all_rows[d*length+i])
    # Change a derived validation input, the cited acceptance bit, and
    # a parent. Each change must be noticed by the old instruction ROM.
    altered = 0
    for d in range(COUNT):
        for i in faults[d]:
            begin = i * BLOCK
            for n, field in ((begin, 7), (begin + OUT + 1, 7), (begin + OUT + 2, 1)):
                slot = (d * length + n) * SIZE + field
                current[slot] ^= 1
                assert not execute((0, d, n, final), current, old)[-1]
                current[slot] ^= 1
                altered += 1
    good = sum(sum(sum(a) for a in b) for b in verdicts)
    print("base rows", len(rows), "pass", good, "diagonal faults", list(map(len, faults)))
    print("expanded", len(all_rows), "bad alterations detected", altered)


if __name__ == "__main__":
    compile_check()
    check_replay()
