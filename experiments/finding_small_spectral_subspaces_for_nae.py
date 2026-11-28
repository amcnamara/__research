"""Rational controls for low spectral bands of a signed NAE diagonal dual."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from regular_sector_spectral_sampler import loss, scaffold, semidefinite


def matrix(n):
    return [[Q(0) for _ in range(n)] for _ in range(n)]


def gram_dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mv(a, v):
    return [gram_dot(row, v) for row in a]


def quadratic(a, v):
    return gram_dot(v, mv(a, v))


def native_matrix(n, clauses):
    h = matrix(n)
    for row in clauses:
        for x, y in combinations(row, 2):
            i, j = abs(x) - 1, abs(y) - 1
            sign = Q(1 if (x > 0) == (y > 0) else -1, 2)
            h[i][j] += sign
            h[j][i] += sign
    return h


def inertia(matrix):
    a = [row[:] for row in matrix]
    neg = pos = zero = 0
    while a:
        n = len(a)
        k = next((i for i in range(n) if a[i][i]), None)
        if k is not None:
            a[0], a[k] = a[k], a[0]
            for row in a:
                row[0], row[k] = row[k], row[0]
            pivot = a[0][0]
            pos += pivot > 0
            neg += pivot < 0
            a = [[a[i][j] - a[i][0] * a[0][j] / pivot for j in range(1, n)]
                 for i in range(1, n)]
        else:
            pair = next(((i, j) for i, j in combinations(range(n), 2) if a[i][j]), None)
            if pair is None:
                zero += n
                break
            i, j = pair
            others = [k for k in range(n) if k not in pair]
            pivot = a[i][j]
            neg += 1
            pos += 1
            a = [[a[h][k] - (a[h][i]*a[j][k] + a[h][j]*a[i][k]) / pivot for k in others]
                 for h in others]
    return neg, zero, pos


def nullspace(a):
    a = [row[:] for row in a]
    n = len(a)
    pivots = []
    for j in range(n):
        i = len(pivots)
        h = next((k for k in range(i, n) if a[k][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        a[i] = [x / a[i][j] for x in a[i]]
        for k in range(n):
            if k != i and a[k][j]:
                a[k] = [v - a[k][j]*w for v, w in zip(a[k], a[i])]
        pivots.append(j)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [Q(0)] * n
            v[j] = 1
            for row, i in enumerate(pivots):
                v[i] = -a[row][j]
            out.append(v)
    return out


def signs(bits, n):
    return [(-1)**(bits >> i & 1) for i in range(n)]


def shifted(a, delta):
    return [[v + (delta if i == j else 0) for j, v in enumerate(row)] for i, row in enumerate(a)]


def audit_fixture(blocks, planted, repeats, extra, *, exact_band):
    n = sum(map(len, blocks))
    k = len(blocks)
    base = scaffold(blocks, planted, (1, 2, 4)) * repeats
    clauses = base + extra
    planted_signs = signs(planted, n)
    a = Q(3 * repeats, 2)
    e = Q(len(extra), 2)
    h = native_matrix(n, clauses)
    y = [-Q(repeats)] * n
    for row in extra:
        # H_c + I_scope/2 is the positive rank-one signed-literal outer product.
        hc = native_matrix(n, [row])
        b = [0] * n
        for lit in row:
            i = abs(lit) - 1
            b[i] = 1 if lit > 0 else -1
            hc[i][i] += Q(1, 2)
            y[i] -= Q(1, 2)
        assert all(2*hc[i][j] == b[i]*b[j] for i in range(n) for j in range(n))
    s = [row[:] for row in h]
    for i in range(n):
        s[i][i] -= y[i]
    q = matrix(n)
    for block in blocks:
        for i in block:
            for j in block:
                q[i][j] = a * planted_signs[i] * planted_signs[j] / len(block)
    residual = [[q[i][j] + s[i][j] - a*(i == j) for j in range(n)] for i in range(n)]
    assert semidefinite(s) and semidefinite(q) and semidefinite(residual)
    assert sum(q[i][i] for i in range(n)) == k*a
    assert sum(y) == -len(clauses) - e
    below, at, above = inertia(shifted(s, -a/2))
    assert below + at <= 2*k and below + at + above == n
    # S >= a(I-P_old) in fact keeps all n-k stiff directions above threshold.
    assert below + at <= k
    band_basis = nullspace(s) if exact_band else []
    if exact_band:
        assert len(band_basis) == below + at
        # In these rational controls every eigenvalue strictly below a
        # equals zero. This evaluates the positive-part trace itself.
        assert inertia(shifted(s, -a))[0] == len(band_basis)
        assert a * len(band_basis) <= sum(q[i][i] for i in range(n))

    perfect = []
    distance = None
    for bits in range(1 << n):
        w = signs(bits, n)
        losses = loss(bits, clauses)
        assert quadratic(h, w) == 4*losses - len(clauses)
        if losses:
            continue
        perfect.append(bits)
        assert 0 <= quadratic(s, w) <= e
        if exact_band:
            # Orthogonalize the public nullspace and test the actual squared
            # distance to the full <=a/2 band without a floating eigensolver.
            if distance is None:
                ortho = []
                for v in band_basis:
                    u = v[:]
                    for t in ortho:
                        c = gram_dot(u, t) / gram_dot(t, t)
                        u = [v0-c*t0 for v0, t0 in zip(u, t)]
                    ortho.append(u)
                distance = []
            dist = n - sum(gram_dot(w, t)**2 / gram_dot(t, t) for t in ortho)
            assert 0 <= dist <= 2*e/a
            distance.append(dist)
    assert perfect
    decoded = set()
    if exact_band:
        # A rational coefficient net on the recovered band, scored on the
        # actual signed clauses. The arbitrary planting is absent here.
        for coeff in product(range(-4, 5), repeat=len(band_basis)):
            v = [sum(c*b[i] for c, b in zip(coeff, band_basis)) for i in range(n)]
            bits = sum((z < 0) << i for i, z in enumerate(v))
            if loss(bits, clauses) == 0:
                decoded.add(bits)
        assert set(perfect) == decoded
    return below + at, distance, len(perfect)


def comparator(scopes, switch):
    n = 1 + max(max(row) for row in scopes)
    # A common rational Gram for unit directions separated by 120 degrees.
    phase = signs(switch, n)
    colors = [i % 3 for i in range(n)]
    gram = [[phase[i]*phase[j]*(1 if colors[i] == colors[j] else -Q(1, 2))
             for j in range(n)] for i in range(n)]
    assert semidefinite(gram) and all(gram[i][i] == 1 for i in range(n))
    rows = scaffold(scopes, switch, (0,))
    assert all(len({colors[i] for i in row}) == 3 for row in scopes)
    h = native_matrix(n, rows)
    dual_max = sum(h[i][j]*gram[i][j] for i in range(n) for j in range(n))
    assert dual_max == -Q(3*len(rows), 2)
    # This explicit feasible y meets the Gram upper bound on every diagonal dual.
    y = [-Q(sum(any(abs(lit) == i+1 for lit in row) for row in rows), 2) for i in range(n)]
    slack = [row[:] for row in h]
    for i in range(n):
        slack[i][i] -= y[i]
    assert semidefinite(slack) and sum(y) == dual_max
    assert any(loss(x, rows) == 0 for x in range(1 << n))
    return -len(rows) - dual_max


def inverse(a):
    n = len(a)
    aug = [list(map(Q, row)) + [Q(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        p = next((j for j in range(i, n) if aug[j][i]), None)
        if p is None:
            return None
        aug[i], aug[p] = aug[p], aug[i]
        scale = aug[i][i]
        aug[i] = [v / scale for v in aug[i]]
        for j in range(n):
            if i != j:
                scale = aug[j][i]
                aug[j] = [v-scale*w for v, w in zip(aug[j], aug[i])]
    return [row[n:] for row in aug]


def anchor_decoder(basis, rows):
    # This search only sees approximate rows of a basis and the native clauses.
    n, d = len(basis), len(basis[0])
    anchors = next(list(a) for a in combinations(range(n), d) if inverse([basis[i] for i in a]))
    while True:
        inv = inverse([basis[i] for i in anchors])
        coeff = [[gram_dot(row, col) for col in zip(*inv)] for row in basis]
        improve = next(((i, j) for i, row in enumerate(coeff) for j, a in enumerate(row) if abs(a) > 2), None)
        if improve is None:
            break
        i, j = improve
        anchors[j] = i
    decoded = set()
    for pattern in product((-1, 1), repeat=d):
        candidate = sum((gram_dot(row, pattern) < 0) << i for i, row in enumerate(coeff))
        if loss(candidate, rows) == 0:
            decoded.add(candidate)
    return decoded, len(anchors)


def weighted_anchors(blocks, planted, links, reps, rng):
    n = 9
    core = scaffold(blocks, planted, (1, 2, 4)) * reps
    extra = scaffold(links, planted, (4,)) * 13
    rows = core + extra
    rng.shuffle(rows)
    # A finite public weight search identifies disjoint scopes with three
    # sign patterns. Extra rows outnumber the stiff ones on this example.
    groups = defaultdict(lambda: defaultdict(list))
    for index, row in enumerate(rows):
        ordered = sorted(row, key=abs)
        scope = tuple(abs(lit)-1 for lit in ordered)
        pattern = tuple((lit < 0) ^ (ordered[0] < 0) for lit in ordered)
        groups[scope][pattern].append(index)
    eligible = [v for v, g in groups.items() if sum(len(group) >= reps for group in g.values()) >= 3]
    cover = next(c for c in combinations(eligible, 3) if len(set().union(*c)) == n)
    selected = set()
    for v in cover:
        large = [g for g in groups[v].values() if len(g) >= reps]
        for g in large[:3]:
            selected.update(g[:reps])
    weighted_h = native_matrix(n, [row for j, row in enumerate(rows) if j in selected])
    y = [-Q(reps)] * n
    assert sum(y) == -len(selected)
    s = shifted(weighted_h, reps)
    a = Q(3*reps, 2)
    q = [[a*(i == j) - s[i][j] for j in range(n)] for i in range(n)]
    assert semidefinite(s) and semidefinite(q) and sum(q[i][i] for i in range(n)) == 3*a
    basis = nullspace(s)
    assert len(basis) == 3
    exact_rows = list(zip(*basis))
    perfect = {x for x in range(1 << n) if loss(x, rows) == 0}
    assert len(perfect) == 6
    assert anchor_decoder(exact_rows, rows) == (perfect, 3)

    # The perturbed span has an explicit nearby vector for each exact word.
    # Recover its exact basis coefficients without access to its planting.
    approximate = [[v + Q(rng.randrange(-1, 2), 10000) for v in r] for r in exact_rows]
    anchor = next(b for b in combinations(range(n), 3) if inverse([exact_rows[i] for i in b]))
    inv = inverse([exact_rows[i] for i in anchor])
    for x in perfect:
        w = signs(x, n)
        coeff = mv(inv, [w[i] for i in anchor])
        assert mv(exact_rows, coeff) == w
        d2 = sum((z-wi)**2 for z, wi in zip(mv(approximate, coeff), w))
        assert 0 < d2 < Q(1, (8*len(basis)+8)**2)
    assert anchor_decoder(approximate, rows) == (perfect, 3)
    return len(selected), len(extra), len(perfect)


def signed_comparator(scopes, switch, rng):
    n = 9
    rows = scaffold(scopes, switch, (0,))
    gauge = signs(switch, n)
    m = matrix(n)
    draws = 0
    for fair in range(3):
        fair_sites = [i for i in range(n) if i % 3 == fair]
        for direction in (-1, 1):
            for free in product((-1, 1), repeat=len(fair_sites)):
                w = [direction if i % 3 == (fair+1) % 3 else -direction for i in range(n)]
                for i, v in zip(fair_sites, free):
                    w[i] = v
                w = [v*g for v, g in zip(w, gauge)]
                assert loss(sum((v < 0) << i for i, v in enumerate(w)), rows) == 0
                for i in range(n):
                    for j in range(n):
                        m[i][j] += w[i]*w[j]
                draws += 1
    m = [[v/draws for v in row] for row in m]
    assert semidefinite(shifted(m, -Q(1, 3)))
    for _ in range(16):
        t = [Q(rng.randrange(-2, 3), 2) for _ in rows]
        assert any(v < 0 for v in t)
        h = matrix(n)
        for coeff, row in zip(t, rows):
            for x, y in combinations(row, 2):
                i, j = abs(x)-1, abs(y)-1
                val = coeff * Q(1 if (x < 0) == (y < 0) else -1, 2)
                h[i][j] += val
                h[j][i] += val
        # A rational feasible S with a=1, Q=0 and k=0.
        y = [-1 - sum(map(abs, row)) for row in h]
        s = [row[:] for row in h]
        for i in range(n):
            s[i][i] -= y[i]
        assert semidefinite(shifted(s, -1))
        e = -sum(t) - sum(y)
        assert e == sum(s[i][j]*m[i][j] for i in range(n) for j in range(n))
        assert e >= sum(s[i][i] for i in range(n))/3 >= Q(n, 3)
    # The all-positive multiplier has S=(1/2) B^T B; its kernel is the
    # pair of color contrasts, which the covariance also certifies exactly.
    hv = native_matrix(n, rows)
    a, k = Q(9, 2), 2
    s = shifted(hv, a)
    q = [[(Q(1, 3) if i % 3 == j % 3 else 0) - Q(1, 9) for j in range(n)] for i in range(n)]
    q = [[a*gauge[i]*gauge[j]*v for j, v in enumerate(row)] for i, row in enumerate(q)]
    assert semidefinite(q) and sum(q[i][i] for i in range(n)) == k*a
    assert semidefinite(shifted([[v+s[i][j] for j, v in enumerate(row)] for i, row in enumerate(q)], -a))
    exact_e = Q(len(rows), 2)
    assert exact_e == sum(s[i][i] for i in range(n))/3 >= a*(n-k)/3
    return draws


def private_padding():
    n = 3
    total = 4*n
    blocks = [(i, n+3*i, n+3*i+1, n+3*i+2) for i in range(n)]
    padding = [tuple(v+1 for v in face) for block in blocks for face in combinations(block, 3)]
    for block in blocks:
        # Index each actual row by its omitted corner.
        local = [row for row in padding if all(v-1 in block for v in row)]
        incidence = [[int(j+1 in next(row for row in local if i+1 not in row)) for j in block]
                     for i in block]
        assert incidence == [[int(i != j) for j in range(4)] for i in range(4)]
        assert inverse(incidence) == [[Q(1, 3)-(i == j) for j in range(4)] for i in range(4)]
    pinned = defaultdict(list)
    for x in range(1 << total):
        balances = [sum((x >> v) & 1 for v in block) for block in blocks]
        assert (loss(x, padding) == 0) == all(h == 2 for h in balances)
        if all(h == 2 for h in balances):
            pinned[x % (1 << n)].append(x)

    projector = matrix(total)
    for block in blocks:
        for i in block[1:]:
            for j in block[1:]:
                projector[i][j] = (i == j) - Q(1, 3)
    assert inertia(projector) == (0, total-2*n, 2*n)
    for source, words in pinned.items():
        assert len(words) == 3**n
        samples = [signs(x, total) for x in words]
        mu = [Q(sum(w[i] for w in samples), len(samples)) for i in range(total)]
        assert mu[:n] == signs(source, n)
        for i, block in enumerate(blocks):
            assert all(mu[v] == -mu[i]/3 for v in block[1:])
        cov = [[Q(sum(w[i]*w[j] for w in samples), len(samples))-mu[i]*mu[j]
                for j in range(total)] for i in range(total)]
        assert cov == [[Q(4, 3)*z for z in row] for row in projector]

    planting = 6
    stiff = scaffold([(0, 1, 2)], planting, (1, 2, 4)) * 2
    neutral = scaffold([(0, 1, 2)], planting, (0, 1, 2, 4))
    for original in (stiff, stiff+neutral):
        m = len(original)
        padded = original + padding
        original_degree = max(sum(any(abs(v) == i+1 for v in row) for row in original) for i in range(n))
        degree = max(sum(any(abs(v) == i+1 for v in row) for row in padded) for i in range(total))
        assert n <= 3*m <= n*original_degree and len(padded) == m + 4*n <= 13*m
        assert degree == original_degree+3
        original_cost = [loss(x, original) for x in range(1 << n)]
        data = [loss(x, padded) for x in range(1 << total)]
        for x, old in enumerate(original_cost):
            fiber = data[x::1 << n]
            assert min(fiber) == old and fiber.count(old) == 3**n
        assert min(data) == min(original_cost) == int(original != stiff)
    rows = stiff + padding
    perfect = [x for x in range(1 << total) if loss(x, rows) == 0]
    assert len(perfect) == 2*3**n

    # With all t=1 the padding contributes one J4 per block to the slack.
    # Each original site also gets its shift from the signed stiff anchor.
    s = native_matrix(total, rows)
    for i in range(total):
        s[i][i] += 1 + 2*(i < n)
    assert semidefinite(s) and len(nullspace(s)) == 2*n+1
    e = Q(7, 2)
    s = shifted(s, e/total)
    assert -len(rows)+sum(s[i][i] for i in range(total)) == e < 4
    for i, j in combinations(range(n), 2):
        for polarity in (-1, 1):
            v = [int(h == i)-polarity*int(h == j) for h in range(total)]
            cert = [[s[h][l]-v[h]*v[l] for l in range(total)] for h in range(total)]
            expected = (-1)**((planting >> i ^ planting >> j) & 1) == polarity
            assert semidefinite(cert) == expected
            for x in perfect:
                w = signs(x, total)
                assert quadratic(s, w) == e
                if expected:
                    assert gram_dot(v, w)**2 <= e and w[i] == polarity*w[j]

    # At allowance four the same domination can hold while the relation fails.
    i, j = blocks[0][1:3]
    v = [int(h == i)-int(h == j) for h in range(total)]
    boundary = matrix(total)
    boundary[i][i] = boundary[j][j] = Q(2)
    assert semidefinite([[v0-v[h]*v[l] for l, v0 in enumerate(row)] for h, row in enumerate(boundary)])
    assert any(gram_dot(v, signs(x, total))**2 == 4 for x in perfect)
    return len(pinned), len(perfect), total, 2*n


def main():
    rng = Random(391247)
    blocks = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
    n = 9
    planted = rng.randrange(1 << n)
    reps = 8
    base_dim, base_dist, base_count = audit_fixture(blocks, planted, reps, [], exact_band=True)
    assert base_dim == 3 and set(base_dist) == {0} and base_count == 8
    # The complete transversal connects the physical scopes, while making the
    # two-dimensional low band an exact rational plane. It excludes the planted
    # vector itself. The finite sign net nevertheless recovers every witness.
    links = list(product(*blocks))
    controlled = scaffold(links, planted, (4,))
    dim, distances, count = audit_fixture(blocks, planted, reps, controlled, exact_band=True)
    assert dim == 2 and set(distances) == {1} and count == 6
    random_counts = []
    for trial in range(12):
        switch = rng.randrange(1 << n)
        chosen = [rng.choice(links) for _ in range(1 + trial % 7)]
        extra = [scaffold([scope], switch, (rng.choice((1, 2, 4)),))[0] for scope in chosen]
        random_counts.append(audit_fixture(blocks, switch, reps, extra, exact_band=False)[2])
    comparator_scopes = list(product((0, 3, 6), (1, 4, 7), (2, 5, 8)))
    deficit = comparator(comparator_scopes, planted)
    selected, extra, decoded = weighted_anchors(blocks, planted, links, reps, rng)
    draws = signed_comparator(comparator_scopes, planted, rng)
    pins, perfect, sites, cov_rank = private_padding()
    print(f"Signed stiff fixtures=14, exhaustive native scores={14 * (1 << n)}; "
          f"arbitrary-link perfect words checked={sum(random_counts)}")
    print(f"Disconnected exact band dimension={base_dim}; connected dimension={dim}, "
          f"squared witness distances={set(distances)}, all {count} witnesses decoded by rational net")
    print(f"Public weighted support selects {selected} stiff rows among {selected+extra}; "
          f"exact and perturbed anchors recover all {decoded} perfect words")
    print(f"Signed-weight comparator samples={draws}, signed feasible diagonal tests=16")
    print(f"Three-color YES comparator exact necessary dual allowance={deficit} on {len(comparator_scopes)} clauses")
    print(f"Private padding: {2*(1 << sites)} physical scores, {pins} pinned covariance matrices of "
          f"rank {cov_rank}, {perfect} perfect words obeying the certified anchor relations")


if __name__ == "__main__":
    main()
