"""One pass on a connected mounted source and the reverse conditional-row test.

Optional argument: directory containing the six binary outputs of
EmitConnectedRingSweep.lean. Without it verify against their recorded hashes.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

from moving_a_witness_at_one_mounted_junction import (
    board_literals, clauses_at, encode, lift, loss, parse, ring, violations,
)


CASES = {
    "one": "abe85ddc2533245a066190ddf5b5c640700e4eefccbcb9b4969a98b5c00c9ba0",
    "both": "bea552b46019e5a5b7ba7b2945d65171361f1f6c7520bebb0ef990fc44708674",
    "none": "7a2d225fbb150bb51a905dd56fdbe43c8a606124d06c3e16c850201802b91097",
}


def words(n):
    return product((0, 1), repeat=n)


def source(m, mode):
    rows = []
    for a in range(0, 2*m, 2):
        for b in range(1, 2*m, 2):
            c = (a % 3 == 0) ^ (b % 3 == 0) ^ (mode == "none" and (a, b) == (0, 1))
            rows.extend([((a+1, 1), (b+1, int(not c))), ((a+1, 0), (b+1, int(c)))])
    pin = ((1, 1), (1, int(mode != "both")))
    return rows + [pin, pin]


def bad(rows, x):
    return tuple(i for i, r in enumerate(rows) if not any(x[v-1] == s for v, s in r))


def incident(rows, x, j):
    return sum(any(v == j+1 for v, _ in rows[i]) for i in bad(rows, x)) % 2


def sweep(rows, n):
    # Multiply each unitary by sqrt(2), and start with the all-ones vector.
    state = {x: 1 for x in words(n)}
    for j in range(n):
        out = Counter()
        for x, w in state.items():
            z = x[:j] + (1-x[j],) + x[j+1:]
            r = incident(rows, x, j)
            assert incident(rows, z, j) == 1-r
            out[x] += w
            out[z] += (2*r-1)*w
        state = out
    assert sum(w*w for w in state.values()) == 4**n
    accepted = {y for y in state if not bad(rows, y)}
    support = {y for y, w in state.items() if w}
    assert all(abs(state[y]) == 2**(n-1) for y in support)
    # Cheaper classical test, including the inconsistent cycle.
    def parity_support(y):
        bits = [incident(rows, y, j) for j in range(n)]
        return all(bits[i] == bits[i % 2] for i in range(n))
    assert accepted <= support == {y for y in state if parity_support(y)}
    # A spanning star in each direction leaves two roots to try.
    parity = {(r[0][0]-1, r[1][0]-1): r[1][1] for r in rows[:-2:2]}
    trial = set()
    for seed in range(2):
        x = [seed] * n
        for b in range(1, n, 2):
            x[b] = seed ^ parity[0, b]
        for a in range(2, n, 2):
            x[a] = x[1] ^ parity[a, 1]
        if not bad(rows, x):
            trial.add(tuple(x))
    assert trial == accepted
    hits = Counter()
    for old in state:
        x = list(old)
        for j in range(n):
            x[j] ^= incident(rows, x, j)
        hits[tuple(x)] += 1
    assert all(hits[y] == 2 for y in accepted)
    return accepted, support, F(len(accepted), 4), F(2*len(accepted), 2**n), F(len(accepted), 2**n)


def mounted(rows, mode, folder, accepted, support):
    n = 6
    sample = next(words(n))
    table, values = board_literals(rows, dict(enumerate(sample, 1)))
    p, _, _ = ring(table, values)
    tape = encode(clauses_at(p))
    assert sha256(tape).hexdigest() == CASES[mode]
    if folder:
        assert encode(rows) == (folder / (mode+".source")).read_bytes()
        assert tape == (folder / (mode+".file")).read_bytes()
    assert list(parse(encode(rows))) == rows
    assert sum(1 for _ in parse(tape)) == 12*len(p)
    lifts, boards = {}, {}
    pin = 3+n+3*len(rows)
    for x in words(n):
        tab, vals = board_literals(rows, dict(enumerate(x, 1)))
        perm, t, _ = ring(tab, vals)
        assert perm == p and tab == table
        loc = lambda k: 7*9*(3*(pin+2*k+1))+5
        assert violations(p, t) == tuple(loc(k)+63*r for k in bad(rows, x) for r in range(3))
        for j in range(n):
            assert incident(rows, x, j) == sum(
                (t[h]+t[h+1]+t[p[h]] != 1)
                for i in range(len(rows)) if j+1 in {v for v, _ in rows[i]}
                for h in [loc(i)]) % 2
        boards[x] = bytes(vals[u] for g in tab for u in g)
        lifts[x] = bytes(t)
    costs = {}
    for y in sorted(support):
        costs[y] = loss(parse(tape), lift(lifts[y]))
        assert (costs[y] == 0) == (y in accepted)
        assert costs[y] == 3*len(bad(rows, y))
    distances = []
    for y in accepted:
        for x, b in boards.items():
            d = sum(i != j for i, j in zip(lifts[x], lifts[y]))
            assert d == 21 * sum(i != j for i, j in zip(b, boards[y]))
            if x != y:
                distances.append(d)
    print(mode, len(p), len(tape), "loss", list(costs.values()), "nonzero distances",
          (min(distances), max(distances)) if distances else None)

def axis(j, prefix, suffix):
    """Noncommuting, unequal entries. An optional earlier control and two later ones."""
    q = F(3, 5) if j % 2 else F(5, 13)
    t = F(4, 5) if j % 2 else F(12, 13)
    if sum(prefix) % 2 ^ (len(suffix) >= 2 and suffix[-2]*suffix[-1]):
        t = -t
    return ((q, -t), (t, q))


def apply(state, j):
    out = Counter()
    for x, a in state.items():
        pre, tail = x[:j], x[j+1:]
        u = axis(j, pre, tail)
        for b in (0, 1):
            out[pre+(b,)+tail] += u[b][x[j]] * a
    return out


def row_paths(z, s):
    """Exhaust the same branching law that one trial samples backwards."""
    if not z:
        yield (), F(1)
        return
    j = len(z)-1
    for b, t in enumerate(axis(j, z[:j], s)[z[j]]):
        for x, r in row_paths(z[:j], (b,)+s):
            yield x+(b,), r*t


def exact_prefix_test(n=4):
    zeros, total, tested = 0, 0, 0
    for sparse in [True, False]:
        def initial(x):
            a = F(1)
            for j, b in enumerate(x):
                if sparse and j == 1:
                    a *= int(x[0] == b)
                else:
                    a *= F(3+b, 5)
            return a*(-1)**(x[0]*x[-1]*x[-2])
        init = {x: initial(x) for x in words(n)}
        assert sum(a*a for a in init.values()) == 1
        assert apply(apply(init, 0), 1) != apply(apply(init, 1), 0)
        state = init
        for j in range(n):
            state = apply(state, j)
        for k in range(n+1):
            for z in words(k):
                tested += 1
                expectation = F(0)
                mass = F(0)
                for s in words(n-k):
                    row = list(row_paths(z, s))
                    assert sum(b*b for _, b in row) == 1
                    for (x, rx), (u, ru) in product(row, repeat=2):
                        a, b = init[x+s]*ru, init[u+s]*rx
                        den = a*a + b*b
                        total += 1
                        zeros += not den
                        score = 2*a*b/den if den else F(0)
                        assert abs(score) <= 1
                        expectation += a*a*score
                        mass += a*a
                assert mass == 1
                assert expectation == sum(a*a for x, a in state.items() if x[:k] == z)
    assert zeros
    print("noncommuting prefixes, trials, zero denominators", tested, total, zeros)


def main(folder):
    exact_prefix_test()
    for m in [3, 5]:
        for mode, count in zip(CASES, [1, 2, 0]):
            rows = source(m, mode)
            legal, out, q, repair, dephased = sweep(rows, 2*m)
            assert len(legal) == count
            print(m, mode, "clean/ordered repair/dephased", q, repair, dephased, flush=True)
            if m == 3:
                mounted(rows, mode, folder, legal, out)


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
