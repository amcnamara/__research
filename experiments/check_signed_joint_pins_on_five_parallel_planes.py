"""Signed assignments and both public address calculations on a ten-site circuit."""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random
from sys import argv

from compressed_public_address_on_a_verified_sat_assignment import Field, Selector
from local_prime_equations_for_a_first_public_prism_pair import independent
from recover_a_public_pair_from_five_parallel_planes import read


def circuit(p):
    # Signed coefficients on a pair-linear circuit with zero column sums.
    assert p == 47
    return [
        {1: 13, 5: 33, 8: 11}, {0: 41, 2: 30, 6: 33},
        {1: 17, 2: 27, 3: 31}, {0: 27, 4: 18, 5: 27},
        {3: 16, 4: 27, 6: 35}, {4: 16, 7: 31, 8: 43},
        {6: 40, 8: 40, 9: 34}, {2: 37, 5: 13, 9: 38},
        {5: 21, 6: 33, 7: 36}, {0: 26, 7: 27, 9: 12},
        {1: 17, 4: 33, 9: 10},
    ]


def formula(coeff, p, seed, changed):
    offsets = [23*int(changed)] + [0]*(len(coeff)-1)
    result = formula_with_offsets(coeff, p, seed, offsets)
    assert all(v == p-5 for v in result[-1].values())
    return result


def formula_with_offsets(coeff, p, seed, offsets):
    n = max(max(row) for row in coeff) + 1
    assert set().union(*map(set, coeff)) == set(range(n))
    assert len(offsets) == len(coeff)
    rng = Random(seed)
    names = rng.sample(range(1, n*(2*p-3)+4), n*(2*p-3)+3)

    def take():
        return names.pop()*rng.choice((-1, 1))

    pad = [take() for _ in range(3)]
    planted = {abs(x): int(x < 0) for x in pad}
    common = [tuple(-x if a >> j & 1 else x for j, x in enumerate(pad))
              for a in range(1, 8)]
    w = [rng.randrange(p) for _ in range(n)]
    cells = [tuple(take() for _ in range(p)) for _ in range(n)]
    for i, g in enumerate(cells):
        order = rng.sample(g, p)
        hit = order.index(g[w[i]])
        z = [take() for _ in range(p-3)]
        planted.update({abs(x): int((j == hit) == (x > 0)) for j, x in enumerate(order)})
        planted.update({abs(x): int((j+1 < hit) == (x > 0)) for j, x in enumerate(z)})
        common.extend((-x, -y, pad[0]) for x, y in combinations(g, 2))
        common.append((order[0], order[1], z[0]))
        common.extend((-a, order[j+2], z[j+1]) for j, a in enumerate(z[:-1]))
        common.append((-z[-1], order[-2], order[-1]))
    assert not names
    pairs = Counter()
    for j, row in enumerate(coeff):
        x, y, z = row
        a, b, c = row.values()
        h = sum(w[i]*t for i, t in row.items()) % p
        h = (h+offsets[j]) % p
        table = []
        for u, v, l in product(range(p), repeat=3):
            if (a*u+b*v+c*l-h+2) % p >= 5:
                table.append((-cells[x][u], -cells[y][v], -cells[z][l]))
        pairs.update(pair for r in table for pair in combinations(sorted(r), 2))
        common.extend(table)
    rng.shuffle(common)
    return [tuple(rng.sample(r, 3)) for r in common], planted, pairs


def real():
    p = 47
    coeff = circuit(p)
    n = len(coeff)-1
    assert n == 10 and len(coeff) == 11
    assert all(sum(row.get(i, 0) for row in coeff) % p == 0 for i in range(n))
    for skip in range(n+1):
        assert len(independent((dict(row) for j, row in enumerate(coeff) if j != skip), p)) == n
    assert all(len(set(s) & set(t)) <= 1 for s, t in combinations(coeff, 2))
    assert 2*(n+1) < 23 < p-2*(n+1)
    yes, word, pairs = formula(coeff, p, 123, False)
    print("sites, raw rows, signed pairs", len(word), len(yes), len(pairs))
    proposal = read(yes)
    assert proposal == word
    print("word recovered")
    for bit in (0, 1):
        result = Selector(proposal, yes, bit)
        if bit == 0:
            field = Field(result.Q)
        assert result.Q == field.q
        point = [0, 1]*19+[2]
        direction = [0]*39
        direction[1] = 1
        hit = result.dense(field, point, direction, 7)
        assert hit
        h = hit & -hit
        h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
        w, tie, stitch = result.address_rows(field, point, direction, 7, h)
        assert sum(w) == 2 and tie == stitch and any(tie)
        print("labels, field, sign, symbol, row answers", result.labels, result.Q,
              bit, hit, w, tie, stitch)
    del result, yes
    no, _, other = formula(coeff, p, 123, True)
    assert other == pairs and read(no) is None
    print("NO, all proper subsystems independent")


def cube(p, t, steps):
    for b in product((0, 1), repeat=3):
        yield tuple((x+y*d) % p for x, y, d in zip(t, b, steps)), (-1)**sum(b)


def marginals(table):
    pairs = Counter()
    for t, k in table.items():
        for i, j in combinations(range(3), 2):
            pairs[i, j, t[i], t[j]] += k
    return {j: k for j, k in pairs.items() if k}


def unit(i):
    return (-1)**i


def weights(p):
    table = {r: prod(map(unit, r)) for r in product(range(p), repeat=3)}
    goal = marginals(table)
    for s in reversed(range(5, p)):
        for i, j in product(range(p), repeat=2):
            r = i, j, (s-2-i-j) % p
            a = table[r]
            for t, sign in cube(p, r, (-1,)*3):
                table[t] -= a*sign
            assert not table.pop(r)
    assert marginals(table) == goal and sum(table.values()) == 1
    assert len(table) == 5*p*p
    for r, v in table.items():
        residue = (sum(r)+2) % p
        assert residue < 5
        steps = (1,)*3 if residue < 2 else (-1,)*3 if residue > 2 else (1, 1, -1)
        tweak = {t: (1-v)*s for t, s in cube(p, r, steps)}
        assert tweak.keys() <= table.keys() and not marginals(tweak)
        assert v + tweak[r] == 1
    print("order, all permitted pins, unadjusted zeros and largest absolute weight",
          p, len(table), list(table.values()).count(0), max(map(abs, table.values())))
    k = 1-table[(0, 0, 0)]
    for t, s in cube(p, (0, 0, 0), (1, 1, -1)):
        table[t] += s*k
    assert table[(0, 0, 0)] == 1 and marginals(table) == goal
    return table


def joint():
    """Exhaust all projected sets of two intersecting ternaries, at order seven."""
    p = 7
    table = weights(p)
    for q in (11, 29, 47):
        weights(q)
    Q = {}
    for t in product(range(p), repeat=5):
        if t[:3] in table and t[2:] in table:
            Q[t] = table[t[:3]]*table[t[2:]]*unit(t[2])
    assert sum(Q.values()) == 1
    edges = (frozenset((0, 1, 2)), frozenset((2, 3, 4)))
    choices = [(), (edges[0],), (edges[1],), edges]
    trials = 0
    for bits in product((0, 1), repeat=5):
        U = {i for i in range(5) if bits[i]}
        def price(F):
            return 2*len(set().union(*F) - U) - 3*len(F), -len(F)
        E = min(choices, key=price)
        W = sorted(U.union(*E))
        assert sum(k for t, k in Q.items() if all(t[i] == 0 for i in W)) == 1
        pinQ = {t: k for t, k in Q.items() if all(t[i] == 0 for i in W)}
        for B in (Q, pinQ):
            for other in product((0, 1), repeat=5):
                raw = Counter()
                for t, k in B.items():
                    raw[tuple(x for x, take in zip(t, other) if take)] += k
                assert sum(raw.values()) == 1
                if B is pinQ:
                    assert all(not any(x for x, i in zip(r, (j for j in range(5) if other[j]))
                                       if i in W) for r in raw)
                trials += 1
        # Compare actual signed AND rational closure marginals with the full join.
        marginal, counts = Counter(), Counter()
        for t, val in Q.items():
            key = tuple(t[i] for i in W)
            marginal[key] += val
            counts[key] += 1
        assert len(set(counts.values())) == 1
        assert len(counts) == p**(len(W)-len(E))*5**len(E)
        for key, val in marginal.items():
            a = dict(zip(W, key))
            w = prod(unit(v) for v in key)
            for e in E:
                r = tuple(a[i] for i in sorted(e))
                w *= table[r]*prod(map(unit, r))
            assert w == val
    print("full join supported words, tested projections", len(Q), trials)


if __name__ == "__main__":
    joint()
    real()
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
