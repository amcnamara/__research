"""Exhaustive checks for affine sections, readout flats and SCC moment updates."""
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def basis(words):
    pivots = {}
    for original in words:
        x = original
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                yield original
                break
            x ^= pivots[p]


def lin(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))


def outputs(B, C):
    n = len(B)
    mask = (1 << n) - 1
    return [((z & mask) & (z >> n)) ^ lin(B, z & mask) ^ lin(C, z >> n)
            for z in range(1 << (2 * n))]


def sections(F, n):
    # Six unoriented affine lines per binary plane. Use an endpoint as origin.
    seen = [set() for _ in range(1 << n)]
    for frame in product(combinations(range(4), 2), repeat=n):
        corners = []
        for s in range(1 << n):
            w = [edge[(s >> i) & 1] for i, edge in enumerate(frame)]
            corners.append(sum(((t & 1) << i) | ((t >> 1) << (n + i))
                               for i, t in enumerate(w)))
        values = {F[z] for z in corners}
        if len(values) == 1 << n:
            for z in corners:
                seen[F[z]].add(z)
    return seen


def section_checks():
    flats = forced = 0
    for fields in product(range(4), repeat=4):
        B, C = fields[:2], fields[2:]
        F = outputs(B, C)
        fibers = [{z for z, v in enumerate(F) if v == a} for a in range(4)]
        assert fibers == sections(F, 2)
        h = sum(((1 ^ (C[i] >> i & 1)) << i) |
                ((1 ^ (B[i] >> i & 1)) << (2 + i)) for i in range(2))
        for fiber in fibers:
            odd_sum = 0
            for z in fiber:
                odd_sum ^= z
            assert len(fiber) % 2 and odd_sum == h
        for q in range(1, 16):
            bad = [a for a, f in enumerate(fibers)
                   if all(parity(q & (z ^ h)) == 0 for z in f)]
            if bad:
                rank = len(list(basis(a ^ bad[0] for a in bad)))
                assert len(bad) == 1 << rank
            flats += 1
            forced += bool(bad)
    return flats, forced


def moment_masks(nbits, k):
    return [sum(1 << i for i in ix) for d in range(k + 1)
            for ix in combinations(range(nbits), d)]


def moment(masks, z):
    return sum(int(z & m == m) << i for i, m in enumerate(masks))


def moment_basis(masks, points):
    representatives = {}
    for z in points:
        representatives.setdefault(moment(masks, z), z)
    return [representatives[v] for v in basis(representatives)]


def composition_checks():
    rng = Random(731)
    count = 0
    for sizes in ([2, 1, 2], [1, 3, 1], [1, 1, 1, 1, 1]):
        n = sum(sizes)
        for _ in range(12):
            B, C = [], []
            old = 0
            for size in sizes:
                last = old + size
                B.extend(rng.randrange(1 << last) for _ in range(size))
                C.extend(rng.randrange(1 << last) for _ in range(size))
                old = last
            F = outputs(B, C)
            a = rng.randrange(1 << n)
            all_points = [z for z, v in enumerate(F) if v == a]
            for k in (1, 2, 3):
                masks = moment_masks(2 * n, k)
                tail, old = [0], 0
                for size in sizes:
                    extended = []
                    for z in tail:
                        for w in range(1 << (2 * size)):
                            candidate = z | ((w % (1 << size)) << old) | ((w >> size) << (n + old))
                            if (F[candidate] ^ a) % (1 << (old + size)) == 0:
                                extended.append(candidate)
                    tail = moment_basis(masks, extended)
                    old += size
                assert all(z in all_points for z in tail)
                assert len(tail) == len(moment_basis(masks, all_points))
                count += 1
    return count


def barycenter(B, C):
    n = len(B)
    return sum(((1 ^ (C[i] >> i & 1)) << i) |
               ((1 ^ (B[i] >> i & 1)) << (n + i)) for i in range(n))


def majority_witness(B, C, a, q, b):
    n = len(B)
    assert parity(barycenter(B, C) & q) == b
    if n == 0:
        return 0
    F = outputs(B, C)  # Tiny test oracle for the substitution, not needed in the algorithm.
    base = (1 ^ (C[0] & 1)) | ((1 ^ (B[0] & 1)) << n)
    for direction in (1, 1 << n, 1 | (1 << n)):
        def lift(w):
            z = base | ((w % (1 << (n - 1))) << 1) | ((w >> (n - 1)) << (n + 1))
            return z ^ (direction if (F[z] ^ a) & 1 else 0)

        origin = lift(0)
        target = (a ^ F[origin]) >> 1
        units = [lift(1 << j) for j in range(2 * (n - 1))]
        cols = [(F[z] ^ F[origin]) >> 1 for z in units]
        rows = [sum(((v >> i) & 1) << j for j, v in enumerate(cols))
                for i in range(n - 1)]
        new_B = [r % (1 << (n - 1)) for r in rows]
        new_C = [r >> (n - 1) for r in rows]
        probe = sum(parity((z ^ origin) & q) << j for j, z in enumerate(units))
        value = b ^ parity(q & origin)
        if parity(barycenter(new_B, new_C) & probe) == value:
            w = majority_witness(new_B, new_C, target, probe, value)
            z = lift(w)
            assert F[z] == a and parity(q & z) == b
            return z
    raise AssertionError("odd parent has an odd branch")


def near_top_parity(B, C, a, test_mask):
    # Sum test monomial times the solution indicator by expanding only terms
    # that can still cover every variable. A linear choice loses one degree.
    n = len(B)
    full = (1 << (2 * n)) - 1
    k = test_mask.bit_count()
    total = 0
    for size in range(min(n, k) + 1):
        for changed in combinations(range(n), size):
            mask = test_mask
            for i in set(range(n)) - set(changed):
                mask |= (1 << i) | (1 << (n + i))
            choices = []
            for i in changed:
                row = B[i] | (C[i] << n)
                terms = [1 << j for j in range(2 * n) if row >> j & 1]
                if not (a >> i & 1):
                    terms.append(0)
                choices.append(terms)
            for combination in product(*choices):
                support = mask
                for term in combination:
                    support |= term
                total ^= support == full
    return total


def descent_checks():
    rng = Random(310)
    witnesses = moments = 0
    for n in range(1, 6):
        for _ in range(8):
            B, C = [[rng.randrange(1 << n) for i in range(n)] for side in range(2)]
            a = rng.randrange(1 << n)
            F = outputs(B, C)
            q = rng.randrange(1 << (2 * n))
            b = parity(q & barycenter(B, C))
            z = majority_witness(B, C, a, q, b)
            assert F[z] == a and parity(q & z) == b
            witnesses += 1
            fiber = [z for z, v in enumerate(F) if v == a]
            for m in moment_masks(2 * n, 3):
                expected = sum(z & m == m for z in fiber) % 2
                assert near_top_parity(B, C, a, m) == expected
                moments += 1
    return witnesses, moments


def field4_mul(x, y):
    z = ((x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0))
    return z ^ (7 if z & 4 else 0)


def path_check(B, C, q):
    n = len(B)
    F = outputs(B, C)
    q_support = [i for i in range(n) if q & ((1 << i) | (1 << (n + i)))]
    paths = {i: [i] for i in q_support}
    todo = q_support[:]
    for i in todo:
        for j in range(n):
            if j not in paths and ((B[i] | C[i]) >> j & 1):
                paths[j] = paths[i] + [j]
                todo.append(j)
    reach = sum(1 << i for i in todo)
    candidates = set()
    for a in range(1 << n):
        for path in paths.values():
            sites = list(range(n))
            G = [v ^ a for v in F]
            probe = [parity(z & q) for z in range(len(F))]
            for vertex in path[:-1]:
                m = len(sites)
                i = sites.index(vertex)
                ux, uy = 1 << i, 1 << (m + i)
                bx = (G[ux] ^ G[0]) >> i & 1
                cy = (G[uy] ^ G[0]) >> i & 1
                anchor = ((1 ^ cy) << i) | ((1 ^ bx) << (m + i))
                direction = next(d for d in (ux, uy, ux | uy) if probe[d] ^ probe[0])
                others = [j for j in range(2*m) if j not in (i, m+i)]
                lift = []
                for w in range(1 << len(others)):
                    z = anchor | sum(((w >> r) & 1) << j for r,j in enumerate(others))
                    if G[z] >> i & 1:
                        z ^= direction
                    assert not G[z] >> i & 1
                    lift.append(z)
                probe = [probe[z] for z in lift]
                G = [(G[z] & (ux-1)) | ((G[z] >> (i+1)) << i) for z in lift]
                sites.pop(i)
            m = len(sites)
            i = sites.index(path[-1])
            assert probe[0] != probe[1 << i] or probe[0] != probe[1 << (m + i)]
            fiber = [w for w, v in enumerate(G) if v == 0]
            h = 0
            for w in fiber:
                h ^= w
            covariance = 0
            for w in fiber:
                if probe[w] ^ probe[h]:
                    covariance ^= w ^ h
            if covariance & ((1 << i) | (1 << (m + i))):
                assert {parity(z & q) for z, v in enumerate(F) if v == a} == {0, 1}
                break
        else:
            candidates.add(a & reach)
    assert len(candidates) <= 1
    return len(candidates)


def mixed_negative():
    B, C, a = [2, 5, 2], [4, 1, 3], 6
    F = outputs(B, C)
    for i in range(3):
        cross = [((B[j] >> i & 1) | ((C[j] >> i & 1) << 1)) for j in range(3) if i != j]
        assert len(list(basis(cross))) == 2
    s = [z for z, f in enumerate(F) if f == a]
    assert s == [8, 17, 20, 27, 35, 55, 61]
    assert [q for q in range(1,64) if len({parity(z & q) for z in s}) == 1] == [53]
    for i in range(3):
        assert {parity(z & 53) for z, f in enumerate(F) if not (f ^ a) & ~(1 << i)} == {0,1}


def reach_checks():
    rng = Random(71)
    cases = survivors = 0
    for n, repeats in ((2, 36), (3, 30), (4, 12)):
        for _ in range(repeats):
            B, C = [[rng.randrange(1 << n) for i in range(n)] for side in range(2)]
            for q in range(1, 1 << (2*n)) if n == 2 else (rng.randrange(1, 1 << (2*n)),):
                survivors += path_check(B, C, q)
                cases += 1
    return cases, survivors


def finite_field_checks():
    rng = Random(47)
    cover_checks = weighted_checks = 0
    # Coordinates per site are x_0,x_1,y_0,y_1 in the field polynomial basis.
    def mul_at(z):
        return field4_mul(z & 3, z >> 2 & 3)

    lines = [[v | ((field4_mul(slope, v) ^ intercept) << 2) for v in range(4)]
             for slope in range(4) for intercept in range(4)]
    lines += [[i | (v << 2) for v in range(4)] for i in range(4)]
    for _ in range(48):
        rows = [rng.randrange(256) for _ in range(4)]
        a = rng.randrange(16)
        for site in (0, 1):
            local = [mul_at(v) ^ (lin(rows, v << (4 * site)) >> (2 * site) & 3)
                     for v in range(16)]
            good = [line for line in lines if len({local[v] for v in line}) == 4]
            assert all(sum(v in line for line in good) % 2 for v in range(16))
            cover_checks += 1
        F = [mul_at(z) ^ (mul_at(z >> 4) << 2) ^ lin(rows, z) for z in range(256)]
        # Changes in quadratic moments are unchanged by the linear perturbation.
        pure = [mul_at(z) ^ (mul_at(z >> 4) << 2) for z in range(256)]
        pairs = moment_masks(8, 2)
        for func in (F, pure):
            aggregate = [0] * 16
            for z, addr in enumerate(func):
                aggregate[addr] ^= moment(pairs, z)
            changes = [w ^ aggregate[0] for w in aggregate]
            if func is F:
                coupled = changes
            else:
                assert changes == coupled
        for test in moment_masks(8, 2):
            computed = 0
            for d in range(test.bit_count() + 1):
                for defects in combinations(range(4), d):
                    choices = [[1 << j for j in range(8) if rows[i] >> j & 1] +
                               ([] if a >> i & 1 else [0]) for i in defects]
                    for terms in product(*choices):
                        mask = test
                        for term in terms:
                            mask |= term
                        bit = 1
                        for site in (0, 1):
                            localmask = mask >> (4 * site) & 15
                            req = sum(1 << j for j in range(2) if 2*site+j not in defects)
                            bit &= sum(v & localmask == localmask and mul_at(v) & req == req
                                       for v in range(16)) % 2
                        computed ^= bit
            assert computed == sum(F[z] == a and z & test == test for z in range(256)) % 2
            weighted_checks += 1
    return cover_checks, weighted_checks


def symmetric_checks():
    n = 4
    rng = Random(119)
    checks = exceptional = 0
    for _ in range(96):
        C = [0] * n
        for i, j in combinations(range(n), 2):
            if rng.randrange(2):
                C[i] |= 1 << j
                C[j] |= 1 << i
        B = [rng.randrange(1 << n) for _ in range(n)]
        F = outputs(B, C)
        inv = [x for x in range(1 << n)
               if len(list(basis(c ^ (x & (1 << i)) for i, c in enumerate(C)))) == n]
        x0 = inv[0]
        M = [c ^ (x0 & (1 << i)) for i, c in enumerate(C)]
        U = [next(x for x in range(1 << n) if lin(M, x) == 1 << i) for i in range(n)]
        K = [u ^ (1 << i) for i, u in enumerate(U)]
        gens = [(1 << i) for i in range(n) if K[i] >> i & 1]
        gens += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                 if K[i] >> j & 1 and not ((K[i] >> i & 1) and (K[j] >> j & 1))]
        assert all(x0 ^ z in inv for z in gens)
        assert len(list(basis(gens))) == len(list(basis(x ^ x0 for x in inv)))
        for p in range(1, 1 << n):
            if any(parity(p & g) for g in gens):
                continue
            bad = []
            for a in range(1 << n):
                accepts = any(parity(U[i] & (a ^ lin(B, x0 ^ (1 << i)))) == 0
                              for i in range(n) if p >> i & 1)
                if accepts:
                    assert any(v == a and parity((z ^ x0) & p)
                               for z, v in enumerate(F))
                else:
                    bad.append(a)
                checks += 1
            assert len(bad) == 1 << (n - p.bit_count())
            exceptional += len(bad)
    return checks, exceptional


if __name__ == '__main__':
    f, b = section_checks()
    s, e = symmetric_checks()
    w, m = descent_checks()
    fc, fw = finite_field_checks()
    rc, rs = reach_checks()
    mixed_negative()
    print(f'256 full line-frame covers, {f} probe flats ({b} nonempty), '
          f'{composition_checks()} exact SCC moment bases, {s} symmetric opposite-target checks '
          f'({e} exceptional to singleton toggles), {w} majority witnesses, {m} near-top moments, '
          f'{fc} field-line covers, {fw} finite-field weighted parities and {rc} reachability checks '
          f'({rs} candidates survived).')
