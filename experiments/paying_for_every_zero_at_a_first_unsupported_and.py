"""Two genuine NOs for all earlier signals, maximum rank at their first join.

Use the full catalogue on six variables. Permission 1 permits the clause
to be omitted. Literals are free. Every reached internal dual is paid for.
"""

from collections import defaultdict
from itertools import product

import z3
from reading_the_same_sat_bit_between_two_different_cuts import (
    Gates,
    Graph,
    decode_corner,
    implies,
    words,
)

W = words(6)
N = 160
CUT = 152
BYTE = 255
FRONT = 14 * 8
MASK = (1 << N) - 1
L = (1 << CUT) - 1


def positions(w):
    while w:
        a = w & -w
        yield a.bit_length() - 1
        w ^= a


def marked(x, a):
    """Put the assignment number first and list the other permissions in order."""
    assert W[a] & x == W[a]
    spare = [i for i in range(FRONT) if not (W[a] >> i) & 1]
    assert len(spare) + 6 == FRONT - 8
    return (
        ((x >> FRONT) << FRONT)
        | (a << 8)
        | sum(((x >> i) & 1) << (14 + j) for j, i in enumerate(spare))
    )


def restore(d, raw, good):
    ans = []
    for j in range(14):
        hit = []
        for k in range(8):
            literals = decode_corner(6, 8 * j + k)
            hit.append(d.all(raw[7 + abs(u)] ^ int(u > 0) for u in literals))
        for k in range(8):
            alt = []
            for t in range(8):
                if k == t:
                    alt.append(hit[t])
                else:
                    skip = int(t < k)
                    alt.append(d.meet(hit[t], raw[14 + 7 * j + k - skip]))
            back = d.meet(good ^ 1, d.any(alt))
            ans.append(d.join(back, d.meet(good, raw[8 * j + k])))
    return ans + raw[FRONT:]


def counter(d, inputs):
    """Only O(p) compressions and prefix gates for every possible final weight."""
    p = len(inputs)
    bins = defaultdict(list)
    bins[0] = inputs.copy()
    bits = []
    for j in range(p.bit_length()):
        row = bins[j]
        while len(row) >= 2:
            a, b = row.pop(), row.pop()
            c = row.pop() if row else 0
            w = d.xor(a, b)
            bins[j + 1].append(d.join(d.meet(a, b), d.meet(w, c)))
            row.append(d.xor(w, c))
        bits.append(row[0])
    prefixes = [1]
    for z in reversed(bits):
        prefixes = [d.meet(v, r) for v in prefixes for r in (z ^ 1, z)]
    return prefixes[: p + 1]


def sat(d, signals):
    return d.any(d.all(signals[i] for i in positions(w)) for w in W)


def columns(rows):
    return [sum(((v >> i) & 1) << j for j, v in enumerate(rows)) for i in range(N)]


def batch(test, xs):
    a, d, _raw, restored, good, first, g, solver, bare, wrong, pick, extra = test
    yes = [x for x, _ in xs]
    lft = [x & L for x in yes]
    rgt = [marked(x, b) for x, b in xs]
    assert all(not (z >> CUT) for z in lft)
    assert all(not (z & BYTE) for z in rgt)
    full = (1 << len(xs)) - 1
    inputs = columns(yes)
    V, U, Z = [d.evaluate(t, full) for t in (inputs, columns(lft), columns(rgt))]
    assert V[good] == U[good] == full and Z[good] == 0
    assert [V[u] for u in restored] == [Z[u] for u in restored] == inputs
    assert V[bare] == full and U[bare] == Z[bare] == 0
    assert V[g.out] == full and U[g.out] == Z[g.out] == 0
    # Omitting the marker guard incorrectly accepts the whole second batch.
    assert Z[solver] == Z[wrong] == full and V[wrong] == full
    assert check_layout(g, V) == full and check_layout(g, Z) == 0
    # Check every reachable sign preceding the AND layer, not just a proof.
    for t in g.labels:
        if t < first:
            assert not V[t] & ~(U[t] | Z[t])
    groups = defaultdict(int)
    for j, x in enumerate(yes):
        k = ((x & pick).bit_count(), (x & extra).bit_count())
        groups[k] |= 1 << j
    for k, gate in a.items():
        assert V[gate] == groups.get(k, 0)
        assert U[gate] == Z[gate] == 0
        left, right = g.rows[gate]
        assert not gate & 1 and max(left, right) < first
    assert sum(z.bit_count() for z in groups.values()) == len(xs)
    return len(xs)


def check_layout(g, V):
    table = g.eval(V)
    assert all(V[k] == z for k, z in table.items())
    return table[g.out]


def symbolic(d, raw, restored, good, bare, solver):
    """Globally verify the marker identity before adjoining the weight partition."""
    x = [z3.Bool(f"x{i}") for i in range(N)]
    values = {0: z3.BoolVal(False), 1: z3.BoolVal(True)}
    for i, u in enumerate(x):
        values[raw[i]], values[raw[i] ^ 1] = u, z3.Not(u)
    for a in [solver, bare]:
        values.update(Graph(d, a).eval(values))
    yes = z3.Or([z3.And([x[i] for i in positions(w)]) for w in W])
    assert implies(yes, values[good])
    assert implies(
        values[good], z3.And([values[t] == v for t, v in zip(restored, x, strict=True)])
    )
    assert implies(z3.BoolVal(True), values[bare] == yes)
    assert implies(z3.BoolVal(True), z3.And(values[good], values[solver]) == yes)


def make(full):
    d = Gates(N)
    raw = [d.var(i) for i in range(N)]
    bare = sat(d, raw)  # Only for comparison, outside the charged cone.
    good = d.any(raw[:8])
    restored = restore(d, raw, good)
    solver = sat(d, restored)
    if full:
        symbolic(d, raw, restored, good, bare, solver)
    pick = L if full else sum(1 << (8 * j) for j in range(10))
    extra = (MASK ^ L) if full else 0
    A = [d.meet(good, z) for z in counter(d, [raw[i] for i in positions(pick)])]
    H = counter(d, raw[CUT:]) if extra else [1]
    B = [d.meet(solver, z) for z in H]
    all_arms = {
        (i, j): d.meet(A[i], B[j]) for i, j in product(range(len(A)), range(len(B)))
    }
    first = min(all_arms.values())
    out = d.any(all_arms.values())
    wrong = d.join(out, good ^ 1)
    g = Graph(d, out)
    assert all(t in g.rows for t in all_arms.values())
    assert len(set(all_arms.values())) == len(all_arms)
    assert all(k < first or k in all_arms.values() or k & 1 for k in g.rows)
    print(
        "full" if full else "projection",
        len(Graph(d, bare).rows),
        len(Graph(d, solver).rows),
        g.summary,
        len(g.rows),
        len(all_arms),
        sum(t < first for t in g.labels),
        len(Graph(d, wrong).rows),
    )
    return all_arms, d, raw, restored, good, first, g, solver, bare, wrong, pick, extra


def main():
    assert all(w.bit_count() == 20 for w in W)
    test = make(True)
    checked = 0
    for b, w in enumerate(W):
        lo = list(positions(L & ~w))
        hi = list(positions((MASK ^ L) & ~w))
        # All 134 by 8 feasible weight pairs above this fixed satisfying word.
        xs = []
        for i in range(len(lo) + 1):
            for j in range(len(hi) + 1):
                x = w | sum(1 << u for u in lo[:i] + hi[:j])
                xs.append((x, b))
        checked += batch(test, xs)
    print("signed samples", checked)
    small = make(False)
    free = list(positions(small[-2]))
    assert not W[0] & small[-2]
    xs = [
        (W[0] | sum(1 << i for j, i in enumerate(free) if z >> j & 1), 0)
        for z in range(1 << len(free))
    ]
    print("ten unrestricted switches", batch(small, xs))


if __name__ == "__main__":
    main()
