"""Fourth singular moments from truth tables, polar coefficients, affine pins and real circuits."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from random import Random

from affine_cuts_of_seventh_power_trace import SeventhPowerTrace, purity_bound, quadratic_pair_basis
from check_reversible_grid_decision_ranks import force_formula, prime_rank
from equality_sign_queries import rank


def span(basis):
    words = [0]
    for v in basis:
        words.extend([x ^ v for x in words])
    return tuple(sorted(words))


def all_spaces(n, dim):
    return {span(vs) for vs in combinations(range(1, 1 << n), dim) if rank(vs) == dim}


def directional_controls():
    totals = Counter()
    for n, modulus, expected in ((4, 31, {4: 14, 16: 1}), (5, 37, {2: 16, 8: 15}),
                                 (8, 283, {4: 234, 16: 21})):
        m = SeventhPowerTrace(modulus)
        fs = tuple(m.decision(i) for i in range(1 << n))
        assert sum(fs) == 1 << (n-1)
        basis4 = [m.field.power(1 << i, 4) for i in range(n)]
        chars = [sum(((m.field.mul(c, x) & m.trace_mask).bit_count() % 2) << i
                     for i, x in enumerate(basis4)) for c in range(1 << n)]
        dist = Counter()
        for a in range(1, 1 << n):
            radical = 0
            for b in range(1 << n):
                constant = fs[0] ^ fs[a] ^ fs[b] ^ fs[a ^ b]
                literal = sum((constant ^ fs[x] ^ fs[x ^ a] ^ fs[x ^ b] ^ fs[x ^ a ^ b]) << i
                              for i, x in enumerate(1 << j for j in range(n)))
                c = m.fourth_power_polar(a, b)
                assert chars[c] == literal
                radical += c == 0
                totals['pairs'] += 1
            dist[radical] += 1
        assert dist == expected
        for word in range(1 << n):
            assert m.invert(m.recode(word)) == word
            totals['inverse_words'] += 1
    return totals


def measured(fs, U, V, origin):
    rows = [sum(fs[origin ^ u ^ v] << i for i, v in enumerate(V)) for u in U]
    energy = sum((len(V)-2*(x ^ y).bit_count())**2 for x in rows for y in rows)
    return F(energy, (len(U)*len(V))**2), rows


def all_complements():
    profiles = {}
    for n, modulus in ((4, 31), (5, 37)):
        m = SeventhPowerTrace(modulus)
        fs = tuple(m.decision(x) for x in range(1 << n))
        left, right = n//2, n-n//2
        radical = [{b for b in range(1 << n) if m.fourth_power_polar(a, b) == 0}
                   for a in range(1 << n)]
        rank_dist = Counter()
        worst = F(0)
        right_spaces = all_spaces(n, right)
        for U in all_spaces(n, left):
            use = set(U[1:])
            for V in right_spaces:
                if not use.isdisjoint(V):
                    continue
                origin = U[-1] ^ V[-1]
                purity, rows = measured(fs, U, V, origin)
                signed = sum(1-2*(fs[origin] ^ fs[origin ^ a] ^ fs[origin ^ b] ^ fs[origin ^ a ^ b])
                             for a in U for b in V if b in radical[a])
                assert purity == F(signed, 1 << n) and purity <= purity_bound(n, 0, left)
                # Min dimension four: every minor of order <=4 has magnitude <=16.
                decision_matrix = [[1-2*(row >> j & 1) for j in range(len(V))] for row in rows]
                actual_rank = prime_rank(decision_matrix, 101)
                assert actual_rank >= ceil(1/purity)
                rank_dist[actual_rank] += 1
                worst = max(worst, purity)
        profiles[n] = (dict(sorted(rank_dist.items())), worst)
    return profiles


def pinned_and_nonlinear_cells():
    m = SeventhPowerTrace(283)
    fs = tuple(m.decision(x) for x in range(256))
    rng = Random(94812)
    cells = comparisons = 0
    for g in range(4):
        checked = defaultdict(dict)
        program = []
        for _ in range(g):
            a, b, c, u, v = rng.sample(range(8), 5)
            program.append((a, b, c, u, v))
        for x in range(256):
            y, tape = x, 0
            for a, b, c, u, v in program:
                y ^= (y >> u & 1) << v
                left = y >> a & 1
                tape = 2*tape+left
                y ^= (left & (y >> b & 1)) << c
                y ^= (y >> v & 1) << a
            checked[tape][y] = x
        assert sum(map(len, checked.values())) == 256
        for inverse in checked.values():
            zero = min(inverse)
            directions = {y ^ zero for y in inverse}
            assert len(directions) == 1 << rank(directions)
            assert 8-rank(directions) <= g
            for mask in (15, 85, 51, 240):
                out_u = sorted(y for y in directions if y & mask == y)
                out_v = sorted(y for y in directions if y & mask == 0)
                rest = set(inverse)
                while rest:
                    origin = min(rest)
                    x = inverse[origin]
                    U = tuple(inverse[origin ^ u] ^ x for u in out_u)
                    V = tuple(inverse[origin ^ v] ^ x for v in out_v)
                    for u, a in zip(out_u, U):
                        for v, b in zip(out_v, V):
                            assert inverse[origin ^ u ^ v] == x ^ a ^ b
                            rest.remove(origin ^ u ^ v)
                            comparisons += 1
                    left, right = len(U).bit_length()-1, len(V).bit_length()-1
                    codim = 8-left-right
                    assert codim <= 2*g and min(left, right) >= 4-g
                    purity, _ = measured(fs, U, V, x)
                    assert purity <= purity_bound(8, codim, left)
                    cells += 1
    return cells, comparisons


def print_and_subfield():
    rng = Random(41015)
    stats = Counter()
    for model in (SeventhPowerTrace.cyclotomic(0), SeventhPowerTrace(37),
                  SeventhPowerTrace(283), SeventhPowerTrace.cyclotomic(1)):
        inputs = range(model.field.q) if model.n < 10 else [rng.randrange(model.field.q) for _ in range(24)]
        baseline, _ = model.signed_instance(0)
        for x in inputs:
            rows, word = model.signed_instance(x)
            assert model.invert(model.recode(x)) == x
            assert all(row == ((-old[0] if x >> (i-7) & 1 else old[0]), *old[1:])
                       if 7 <= i < 7+model.n else row == old
                       for i, (old, row) in enumerate(zip(baseline, rows)))
            actual = force_formula(rows, model.n)
            assert actual == (word if model.decision(x) else None)
            stats['signed_instances'] += 1
            stats['printed_rows'] += len(rows)
        if model.n % 2 == 0:
            basis = []
            for i in range(model.n):
                v = (1 << i) ^ model.field.power(1 << i, 1 << (model.n//2))
                if rank([*basis, v]) > len(basis):
                    basis.append(v)
            assert len(basis) == model.n//2
            for v in span(basis):
                assert model.decision(v) == 0
                stats['constant_subfield'] += 1
    big = SeventhPowerTrace.cyclotomic(2)
    assert big.n == 100
    for _ in range(64):
        x, a, b = (rng.randrange(big.field.q) for _ in range(3))
        delta = lambda t: big.decision(t) ^ big.decision(t ^ a) ^ big.decision(t ^ b) ^ big.decision(t ^ a ^ b)
        c = big.fourth_power_polar(a, b)
        assert delta(x)^delta(0) == big.field.trace(big.field.mul(c, big.field.power(x, 4)))
        assert big.invert(big.recode(x)) == x
    return stats


def quadratic_controls():
    n = 4
    edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2))
    checks = 0
    for graph in range(1 << len(edges)):
        active = [xy for j, xy in enumerate(edges) if graph >> j & 1]
        homogeneous = [sum((x & xy) == xy for xy in active) % 2 for x in range(1 << n)]
        for affine_mask in range(1 << (n+1)):
            constant = affine_mask >> n
            table = [constant ^ ((affine_mask & x).bit_count() % 2) ^ homogeneous[x] for x in range(1 << n)]
            basis, pairs = quadratic_pair_basis(n, table.__getitem__)
            assert len(basis) == rank(basis) == n
            linear = sum((table[v] ^ constant) << i for i, v in enumerate(basis))
            for y in range(1 << n):
                x = 0
                for i, b in enumerate(basis):
                    if y >> i & 1:
                        x ^= b
                form = (linear & y).bit_count()+sum((y >> (2*j) & 3) == 3 for j in range(pairs))
                assert table[x] == constant ^ (form % 2)
                checks += 1
    return checks


if __name__ == "__main__":
    directions = directional_controls()
    profiles = all_complements()
    cells, comparisons = pinned_and_nonlinear_cells()
    stats = print_and_subfield()
    quadratic = quadratic_controls()
    print(f"{directions['pairs']} polar coefficient comparisons, {directions['inverse_words']} inverse words.")
    print("All complementary subspaces by degree, real rank counts and worst purity:", profiles)
    print(f"{cells} affine product cells after Toffoli and linear gates, {comparisons} product extensions.")
    print(f"{stats['signed_instances']} signed formulas, {stats['printed_rows']} printed rows, "
          f"{stats['constant_subfield']} constant-subfield words, 64 degree-100 inverse/derivative tests.")
    print("Certified half-cut exact rank at degrees 20 and 100:",
          *(ceil(1/purity_bound(n, 0, n//2)) for n in (20, 100)))
    print(f"{quadratic} normal-form word checks on all 2048 four-variable quadratics.")
