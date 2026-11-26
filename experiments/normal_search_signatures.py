"""Check normal-only moment bounds, sparse recovery, and odd-modulus count filters."""

from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def solve_words(masks, target):
    solutions = []
    for z in range(1 << (3 * len(masks))):
        for i, (a, b) in enumerate(masks):
            yi = ((target >> (2*i)) & 3) ^ parity(a & z) ^ (2 * parity(b & z))
            if bool((z >> (3*i)) & 7) == bool(yi):
                break
        else:
            solutions.append(z)
    return solutions


def superset_moments(words, n):
    m = [0] * (1 << n)
    for x in words:
        m[x] ^= 1
    for j in range(n):
        for x in range(1 << n):
            if not (x >> j & 1):
                m[x] ^= m[x | (1 << j)]
    return m


def cross(a, b):
    out = 0
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        out |= (((a >> j & 1) * (b >> k & 1)) ^ ((b >> j & 1) * (a >> k & 1))) << i
    return out


def check_moments():
    rng = Random(3571)
    tested, bary = 0, 0
    instances = [[(a, b)] for a, b in product(range(8), repeat=2)]
    for t, number in ((2, 13), (3, 3)):
        instances.extend([[(rng.getrandbits(3*t), rng.getrandbits(3*t)) for _ in range(t)]
                          for _ in range(number)])
    for masks in instances:
        t, n = len(masks), 3 * len(masks)
        coeff = []
        center = sum(cross((a >> (3*i)) & 7, (b >> (3*i)) & 7) << (3*i)
                     for i, (a, b) in enumerate(masks))
        for u in range(1 << (2*t)):
            words = solve_words(masks, u)
            assert len(words) % 2 == 1
            actual = 0
            for z in words:
                actual ^= z
            assert actual == center
            bary += 1
            coeff.append(superset_moments(words, n))
        for bit in range(2*t):
            for u in range(1 << (2*t)):
                if u >> bit & 1:
                    coeff[u] = [a ^ b for a, b in zip(coeff[u], coeff[u ^ (1 << bit)])]
        for monomial in range(1 << n):
            used = sum(bool(monomial & (7 << (3*i))) for i in range(t))
            bound = monomial.bit_count() - used
            assert all(not row[monomial] or u.bit_count() <= bound for u, row in enumerate(coeff))
            tested += 1
    return tested, bary


def check_decoders():
    tested = 0
    for u, v in product(range(2), repeat=2):
        answers = solve_words([(0, 0)], (1 ^ u) + 2 * (1 ^ v))
        assert all(int(z != 0) == (u * v) for z in answers)
        tested += len(answers)
    for u in (0, 1):
        answers = solve_words([(4, 0)], 2 * (1 ^ u))
        assert all(int(bool(z & 3)) == u for z in answers)
        tested += len(answers)
    return tested


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def check_sparse_recovery():
    # Independent implementation by testing candidate joint eigenvalues of the moment pencil.
    rng = Random(5573)
    tests = 0
    for n in range(1, 7):
        for _ in range(15):
            cap = min(9, 1 << n)
            k = rng.choice(range(1, cap + 1, 2))
            words = rng.sample(range(1 << n), k)
            table = superset_moments(words, n)
            degree = (k-1).bit_length()
            monomials = [x for x in range(1 << n) if x.bit_count() <= degree]
            gram = [sum(table[x | y] << j for j, y in enumerate(monomials)) for x in monomials]
            basis_rows, basis = [], []
            for x, row in zip(monomials, gram):
                if rank(basis_rows + [row]) > len(basis):
                    basis.append(x)
                    basis_rows.append(row)
            assert len(basis) == k
            g = [sum(table[x | y] << j for j, y in enumerate(basis)) for x in basis]
            assert rank(g) == k
            matrices = [[sum(table[x | y | (1 << s)] << j for j, y in enumerate(basis))
                         for x in basis] for s in range(n)]
            recovered = set()
            for a in range(1 << n):
                rows = [v ^ (g[j] if (a >> s & 1) else 0)
                        for s, gs in enumerate(matrices) for j, v in enumerate(gs)]
                if rank(rows) < k:
                    recovered.add(a)
            assert recovered == set(words)
            tests += 1
    return tests


def tail_steps(m):
    assert m > 0 and m % 2
    out = []
    while m != 1:
        if m % 4 == 3:
            out.append('double')
            m = (m-1) // 2
        else:
            out.append('add')
            m -= 2
    return out


def tail_counts(steps):
    counts = [1, 1]
    for step in reversed(steps):
        updated = []
        for h in (0, 1):
            total = 0
            for z in range(8):
                y = (z >> 2) + 2*(1 ^ h)
                if bool(z) != bool(y):
                    hnext = (z & 1) ^ (h if step == 'add' else 0)
                    total += counts[hnext]
            updated.append(total)
        counts = updated
    return counts


def canonical_dag_count(rows):
    def visit(i, z):
        if i == len(rows):
            return 1
        out = 0
        c0, c1, a, b = rows[i]
        for word in range(8):
            extended = z | (word << (3*i))
            y = (c0 ^ parity(a & extended)) + 2*(c1 ^ parity(b & extended))
            if bool(word) != bool(y):
                out += visit(i+1, extended)
        return out
    return visit(0, 0)


def explicit_nor_count(m):
    # Two free bits, one NOR, then filters for their local codes and the answer.
    rows = [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 1, 1 << 3)]
    failed = [(1, 1 << 1), (0, 1 << 2), (1, 1 << 4), (0, 1 << 5),
              (0, 1 << 7), (0, 1 << 8), (1, 1 << 6)]
    for const, mask in failed:
        for step in tail_steps(m):
            j = len(rows)
            rows.append((0, 1 ^ const, 1 << (3*j + 2), mask))
            if step == 'double':
                const, mask = 0, 0
            mask ^= 1 << (3*j)
    return canonical_dag_count(rows)


def check_counting():
    trials = 0
    for m in list(range(1, 2001, 2)) + [2**73 + 39, 2**121 + 1]:
        steps = tail_steps(m)
        assert len(steps) <= 2*m.bit_length() and tail_counts(steps) == [1, m]
        trials += 1
    # Count actual compiled normal-word trees. Even a single NOR has many extra solutions.
    counts = [explicit_nor_count(m) for m in (3, 5)]
    assert counts[0] % 3 == 1 and counts[1] % 5 == 1
    return trials, counts


def rank_odd(rows, p):
    pivots = {}
    for row in rows:
        row = list(row)
        for i, a in enumerate(row):
            a %= p
            if not a:
                continue
            if i in pivots:
                row[:] = [(b-a*c) % p for b, c in zip(row, pivots[i])]
            else:
                inv = pow(a, -1, p)
                pivots[i] = [b*inv % p for b in row]
                break
    return len(pivots)


def check_odd_weights():
    trials = 0
    for p, a, b in product((3, 5, 7), range(8), range(8)):
        ys = [(u, v) for u, v in product(range(4), repeat=2) if bool(a) != bool(u) and bool(b) != bool(v)]
        rows = [[(-1) ** (parity(i & u) ^ parity(j & v)) for u, v in ys]
                for i, j in product(range(1, 4), repeat=2)]
        assert rank_odd(rows, p) == len(ys)
        trials += 1
    return trials


def check_binary_weights():
    states = [(z, y) for z, y in product(range(8), range(4)) if bool(z) != bool(y)]
    rows, differences = [], []
    for a, b in product(range(8), repeat=2):
        local = [sum(1 << j for j, (z, y) in enumerate(states)
                     if y ^ parity(a & z) ^ (2 * parity(b & z)) == u) for u in range(4)]
        rows.extend(local)
        differences.extend(v ^ local[0] for v in local[1:])
    return rank(rows), rank(differences)


def hidden_cycle_count(n, sites, mask):
    inside = sum(1 << i for i in sites)
    if mask & ~inside:
        return 0
    if not sites:
        return 3**n
    total = 0
    for initial in range(4):
        counts = [int(v == initial) for v in range(4)]
        for i in sites:
            active = mask >> i & 1
            counts = [sum(c for prev, c in enumerate(counts) if bool(z or active) != bool(prev ^ active))
                      for z in range(4)]
        total += counts[initial]
    return total * 3**(n-len(sites))


def check_hidden_cycles():
    profiles, direct = 0, 0
    for n in range(3, 8):
        for a in [0] + list(range(3, n+1, 2)):
            for sites in combinations(range(n), a):
                mask = sum(1 << i for i in sites)
                fibers = [hidden_cycle_count(n, sites, q) for q in range(1 << n)]
                actual = {u for u, c in enumerate(fibers) if c}
                expected = {u for u in range(1, 1 << n) if u & mask == u} if a else {0}
                assert actual == expected and {u for u, c in enumerate(fibers) if c % 2} == expected
                assert {u for u, flag in enumerate(superset_moments(actual, n)) if flag} == {0, mask}
                if n <= 4:
                    rows = [(4 << (3*j), 0) for j in range(n)]
                    for current, pred in zip(sites, sites[-1:] + sites[:-1]):
                        rows[current] = (rows[current][0] ^ (1 << (3*pred)), 2 << (3*pred))
                    observed = [0] * (1 << n)
                    for z in solve_words(rows, 0):
                        q = sum((z >> (3*j+2) & 1) << j for j in range(n))
                        observed[q] += 1
                    assert observed == fibers
                    direct += 1
                profiles += 1
    return profiles, direct


if __name__ == '__main__':
    print('monomial-degree and barycenter checks', check_moments())
    print('unanimous local decoder words', check_decoders())
    print('sparse moment pencils reconstructed', check_sparse_recovery())
    print('odd filters and explicit NOR counts modulo 3,5', check_counting())
    print('odd-prime two-site Fourier ranks', check_odd_weights())
    local_ranks = check_binary_weights()
    assert local_ranks == (10, 6)
    print('binary fiber and target-difference ranks', local_ranks)
    print('hidden cycle profiles and independent raw checks', check_hidden_cycles())
