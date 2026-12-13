"""Opposite proper formulas with the same signed literal-pair inventory."""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv

from check_signed_joint_pins_on_five_parallel_planes import (
    circuit, formula_with_offsets,
)
from compressed_public_address_on_a_verified_sat_assignment import Field, Selector
from local_prime_equations_for_a_first_public_prism_pair import independent
from recover_a_public_pair_from_five_parallel_planes import center, read
from recover_noncentral_prime_offsets_from_received_signed_dependencies import (
    flow, network, normalize, solve,
)
from recovering_prime_labels_from_partial_public_tables import coordinates


def torus(s, p):
    n = s*s-1
    assert s >= 5 and s % 2 and n % p
    return circulation(s, p, n)


def circulation(s, p, n):
    assert n % p and n//2 > 2*s and s > 2
    h = n//2

    def face(i):
        # Merge opposite faces with a coefficient other than one, then
        # subtract one for zero-based letter group IDs in the printer.
        return (h, 2) if i % n == 0 else (i % n, 1)

    edges, coeff, errors = [], [], []
    for i in range(n):
        for j, d in enumerate((1, s)):
            u, v = i, (i+d) % n
            a, r = face(i)
            b, t = face(i - (s if j == 0 else 1))
            row = {a: r*(-1)**j % p, b: -t*(-1)**j % p, n+j: 1}
            assert len(row) == 3
            edges.append((u, v))
            coeff.append({k-1: x for k, x in row.items()})
            e = 2*(int(u < h)-int(v < h))
            if e == 0 and j == 0 and i % 2 == 0:
                e = 1
            errors.append(e)
    assert len({tuple(sorted(r)) for r in coeff}) == len(edges)
    assert len(independent(map(dict, coeff), p)) == n+1
    return n, edges, coeff, errors


def divergence(n, edges, e):
    assert len(e) == len(edges)
    d = [0]*n
    for (u, v), x in zip(edges, e):
        d[u] += x
        d[v] -= x
    return d


def controls(s, p):
    n, edges, coeff, errors = torus(s, p)
    for i in range(n+1):
        assert not any(x % p for x in divergence(
            n, edges, [row.get(i, 0) for row in coeff]))
    for trial in range(2):
        ee = errors.copy()
        ee[2*(n//2-1)] += trial
        demand = divergence(n, edges, ee)
        assert max(map(abs, demand)) <= 5
        assert sum(demand[:n//2]) == 4*(s+1)+trial
        if not trial:
            assert all(t % 2 for t in demand)
            # Even independent signs per edge cannot make a common
            # absolute offset produce just one odd four-edge divergence.
            assert not any(sum(x) % p == b % p
                           for j in range(3) for x in product((-j, j), repeat=4)
                           for b in set(demand))
        yield coeff, ee, demand


def all_cuts(s, d):
    """Every unoriented cut of the 24-vertex graph, one representative."""
    n, h = len(d), len(d)//2
    assert n == 24 and sum(d) == 0

    def sums(a):
        vals = [0]
        for x in a:
            vals += [v+x for v in vals]
        return vals

    lo, hi = sums(d[:h]), sums(d[h:n-1])
    found = []
    mask = (1 << n) - 1
    for high, x in enumerate(hi):
        for low, y in enumerate(lo):
            cut = high << h | low
            twice = cut << n | cut
            reach = ((cut ^ (twice >> 1)) & mask).bit_count()
            reach += ((cut ^ (twice >> s)) & mask).bit_count()
            if abs(x+y) > 2*reach:
                found.append((cut, abs(x+y)-2*reach))
    return found


def scrambled():
    """Random gauges and independent row signs, no use of the Boolean print."""
    rng = Random(412)
    for s in (5, 7, 9, 11, 13, 15):
        p = 17
        n = s*s-1
        for blocked, (M, e, d) in enumerate(controls(s, p)):
            rows = []
            shifts = [rng.randrange(p) for _ in range(n+1)]
            slopes = [rng.randrange(1, p) for _ in shifts]
            for row, t in zip(M, e):
                a = rng.choice((1, -1))
                move = (t+sum(shifts[i]*x for i, x in row.items())) % p
                r = {i+1: x*slopes[i]*a % p for i, x in row.items()}
                if move:
                    r[0] = a*move % p
                rows.append(r)
            rng.shuffle(rows)
            edges, demands = network(p, rows, n+1)
            assert len(demands) == n
            assert sorted(map(abs, demands)) == sorted(map(abs, d))
            f = flow(edges, demands)
            assert (f is None) == bool(blocked)
            if f is not None:
                assert max(map(abs, f)) <= 2
                assert divergence(n, edges, f) == demands
            if s == 5:
                cuts = all_cuts(s, d)
                assert cuts == ([((1 << (n//2))-1, 1)] if blocked else [])
                print("unoriented subsets per input, violated", 1 << (n-1), cuts)
        print("hidden graph order, dependencies, seam capacity", n, n-1, 4*(s+1))


def actual(s=5):
    p = 17
    old_pairs = None
    for blocked, (M, e, d) in enumerate(controls(s, p)):
        raw, seed, pairs = formula_with_offsets(M, p, 613, e)
        if old_pairs is not None:
            assert pairs == old_pairs
        old_pairs = pairs
        assert read(raw) is None
        chart = coordinates(raw, retain=center, normalize=normalize)
        E, D = network(p, chart[-1], len(chart[1]))
        assert sorted(map(abs, D)) == sorted(map(abs, d))
        got = solve(raw)
        assert (got is None) == bool(blocked)
        print("rows, sites, pairs, graph, obstruction", len(raw), len(seed),
              len(pairs), len(E), len(D), Counter(D), bool(blocked))

        def failed(word):
            return sum(not any(word[abs(l)] == int(l > 0) for l in row)
                       for row in raw)

        assert failed(seed) == blocked
        if blocked:
            continue
        assert got.keys() == seed.keys() and not failed(got)
        print("different named bits", sum(seed[k] != v for k, v in got.items()))
        if s == 5:
            assert got != seed
        for bit in range(2):
            result = Selector(got, raw, bit)
            if bit == 0:
                field = Field(result.Q)
            point = [0, 1]*19+[2]
            direction = [0]*39
            direction[1] = 1
            hit = result.dense(field, point, direction, 7)
            assert hit
            h = hit & -hit
            h = min(h, field.rotation(h), field.rotation(field.rotation(h)))
            w, tie, stitch = result.address_rows(field, point, direction, 7, h)
            assert sum(w) == 2 and tie == stitch and any(tie)
            print("labels, field, mark, symbol, row pairs", result.labels,
                  result.Q, bit, hit, w, tie, stitch)


def small_prime():
    """A star of charge eight. Nearest integer lifts would reject this YES."""
    n, edges, rows, _ = torus(5, 13)
    offsets = [2*(int(u == 0)-int(v == 0)) for u, v in edges]
    b = divergence(n, edges, offsets)
    assert b[0] == 8 and Counter(b) == {8: 1, -2: 4, 0: n-5}
    lifted = [(x+6) % 13-6 for x in b]
    assert sum(lifted) == -13 and flow(edges, lifted) is None
    raw, word, _ = formula_with_offsets(rows, 13, 613, offsets)
    assert all(any(word[abs(l)] == int(l > 0) for l in row) for row in raw)
    assert solve(raw) is None
    print("prime 13, clauses, nearest sum, true sum", len(raw),
          sum(lifted), sum(b))
    n, edges, rows, _ = torus(7, 13)
    h = n//2
    def weight(u, v):
        if h//2 in (u, v):
            return 2 if u != h//2 else -2
        if h+h//2 in (u, v):
            return -2 if u != h+h//2 else 2
        return 2*(int(u < h)-int(v < h))

    offsets = [weight(u, v) for u, v in edges]
    b = divergence(n, edges, offsets)
    lifted = [(x+6) % 13-6 for x in b]
    assert sum(lifted) == 0
    assert sum(b[:h]) == 32 and sum(lifted[:h]) == 45
    assert flow(edges, lifted) is None
    raw, word, _ = formula_with_offsets(rows, 13, 681, offsets)
    assert all(any(word[abs(l)] == int(l > 0) for l in row) for row in raw)
    assert solve(raw) is None
    print("prime 13, clauses, balanced sum, nearest cut, true cut", len(raw),
          sum(lifted), sum(lifted[:h]), sum(b[:h]))


def first():
    p = 47
    E = circuit(p)
    for d in (21, 22, 23):
        raw, _, _ = formula_with_offsets(E, p, 123, [d]+[0]*10)
        assert read(raw) is None
        space = {0}
        for _ in E:
            space = {(x+y) % p for x in space for y in range(-2, 3)}
        uniform = [i for i in range(-2, 3) if (d-len(E)*i) % p == 0]
        assert (d in space) == (d < 23)
        assert uniform == ([2] if d == 22 else [])
        print("one residual, reachable, uniform changes", d, d in space, uniform)
        del raw


if __name__ == "__main__":
    scrambled()
    actual()
    small_prime()
    if "--circuit" in argv:
        first()
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
