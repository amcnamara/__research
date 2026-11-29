"""Separated raw and private coefficients, restrictions and finite Boolean PC closures."""

from collections import Counter, deque
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

from zero_loss_moments_on_the_printed_five_row_source import assemble_paths, literal_truth, petersen_blocks


def bits(mask):
    while mask:
        point = mask & -mask
        yield point.bit_length()-1
        mask ^= point


def incidence(rows):
    q = max(abs(lit) for row in rows for lit in row)
    adj = [set() for _ in range(q+len(rows))]
    for i, row in enumerate(rows, q):
        for lit in row:
            j = abs(lit)-1
            adj[j].add(i)
            adj[i].add(j)
    return q, adj


def balls(adj, radius):
    result = []
    for start in range(len(adj)):
        reached = {start}
        queue = deque([(start, 0)])
        while queue:
            x, d = queue.popleft()
            if d < radius:
                for y in adj[x]-reached:
                    reached.add(y)
                    queue.append((y, d+1))
        result.append(reached)
    return result


def free_centers(rows, centers):
    q, adj = incidence(rows)
    pinned = {}
    force_one = set()
    for site in centers:
        if site < q:
            for j in adj[site]:
                row = rows[j-q]
                lit = next(l for l in row[:2] if abs(l)-1 != site)
                assert abs(lit)-1 not in pinned
                pinned[abs(lit)-1] = int(lit > 0)
                force_one.add(j-q)
        else:
            for lit in rows[site-q][1:]:
                assert abs(lit)-1 not in pinned
                pinned[abs(lit)-1] = int(lit > 0)
    assert set(pinned).isdisjoint(centers)
    residual = {}
    for j, row in enumerate(rows):
        if any(pinned.get(abs(l)-1) == int(l > 0) for l in row):
            continue
        reduced = tuple(l for l in row if abs(l)-1 not in pinned)
        assert len(reduced) in (2, 3) and {abs(l)-1 for l in reduced}.isdisjoint(centers)
        residual[j] = reduced
    pairs = [abs(l) for row in residual.values() if len(row) == 2 for l in row]
    assert len(pairs) == len(set(pairs))
    return pinned, force_one, residual


def boundary_checks(rows, residual, rng, exhaustive):
    keys = list(residual)
    if exhaustive:
        families = ([keys[i] for i in bits(mask)] for mask in range(1, 1 << len(keys)))
    else:
        families = (rng.sample(keys, rng.randint(1, len(keys))) for _ in range(48)) if keys else ()
    count = 0
    for chosen in families:
        u = len(chosen)
        if 8*len({abs(l) for i in chosen for l in rows[i]}) < 15*u:
            continue
        occurrences = Counter(abs(l) for i in chosen for l in residual[i])
        b = sum(len(residual[i]) == 2 for i in chosen)
        boundary = sum(value == 1 for value in occurrences.values())
        assert 8*len(occurrences) >= max(16*b, 15*u-8*b)
        assert 4*boundary >= max(20*b-12*u, 3*u-4*b) and 8*boundary >= u
        count += 1
    return count


def coefficient_checks(rows, centers, pinned, force_one, residual, rng):
    q, adj = incidence(rows)
    tmask = sum(1 << t for t in centers)
    terms = {tmask}
    for _ in range(36):
        terms.add(sum(1 << t for t in rng.sample(range(len(adj)), len(centers))))
    base = rng.getrandbits(q)
    for site, value in pinned.items():
        base = (base & ~(1 << site)) | (value << site)
    parity = 0
    frozen = None
    count = 0
    for word in range(1 << len(centers)):
        x = base
        for j, site in enumerate(centers):
            if site < q:
                x = (x & ~(1 << site)) | ((word >> j & 1) << site)
        all_names = x
        for i, row in enumerate(rows):
            u, v, w = (literal_truth(x, l) for l in row)
            if q+i in centers:
                y = word >> centers.index(q+i) & 1
            else:
                y = 1 if i in force_one else u | v
            all_names |= y << (q+i)
            failures = ((1-v)*u*(1-y), (1-v)*(1-u)*y, (1-w)*(1-y))
            expected = i in residual and all(not literal_truth(x, l) for l in residual[i])
            assert failures == (0, 0, int(expected))
            count += len(failures)
        if frozen is None:
            frozen = all_names & ~tmask
        assert frozen == all_names & ~tmask
        parity ^= sum(all_names & m == m for m in terms) % 2
    assert parity == 1
    return count


def mixed_stars():
    rng = Random(8841)
    stats = Counter()
    templates = [petersen_blocks()]
    for side in (7, 13, 19):
        cycle = [(i+1, side+i+1, (i+1) % side+1) for i in range(side)]
        templates.append(cycle)
        templates.append(cycle+[(side+i+1, 2*side+i+1, 3*side+i+1)
                                for i in range(0, side, 3)])
    for base in templates:
        used = sorted({l for row in base for l in row})
        rename = {l: i for i, l in enumerate(used, 1)}
        base = [tuple(rename[l] for l in row) for row in base]
        q, adj = incidence(base)
        excluded = balls(adj, 11)
        for trial in range(5):
            rows = [tuple(l*(-1 if rng.getrandbits(1) else 1) for l in rng.sample(row, 3))
                    for row in base]
            for start in range(len(adj)):
                order = list(range(len(adj)))
                rng.shuffle(order)
                centers = [start]
                for new in order:
                    if len(centers) < 4 and all(new not in excluded[t] for t in centers):
                        centers.append(new)
                pinned, one, residual = free_centers(rows, centers)
                stats["tested residual subfamilies"] += boundary_checks(
                    rows, residual, rng, len(rows) <= 10)
                stats["projected failures in coefficient differences"] += coefficient_checks(
                    rows, centers, pinned, one, residual, rng)
                stats["separated center sets"] += 1
                stats["mixed raw and private sets"] += min(centers) < q <= max(centers)
                stats["residual binary rows"] += sum(len(row) == 2 for row in residual.values())
    return stats


def product_poly(f, g):
    result = 0
    for a in bits(f):
        for b in bits(g):
            result ^= 1 << (a | b)
    return result


def insert(vector, basis):
    while vector:
        pivot = vector.bit_length()-1
        if pivot not in basis:
            basis[pivot] = vector
            return 1
        vector ^= basis[pivot]
    return 0


def quotient_closure(axioms, v, degree):
    """Least subspace closed under every allowable *multilinear* variable product."""
    allowed = sum(1 << m for m in range(1 << v) if m.bit_count() <= degree)
    basis = {}
    for f in axioms:
        if f & ~allowed == 0:
            insert(f, basis)
    while True:
        old = list(basis.values())
        for i in range(v):
            spill_basis = {}
            x = 1 << (1 << i)
            for f in old:
                value = product_poly(x, f)
                spill, low = value & ~allowed, value & allowed
                while spill:
                    pivot = spill.bit_length()-1
                    if pivot not in spill_basis:
                        spill_basis[pivot] = spill, low
                        break
                    high_part, low_part = spill_basis[pivot]
                    spill ^= high_part
                    low ^= low_part
                else:
                    insert(low, basis)
        if len(old) == len(basis):
            return basis


def projected_axioms(rows, native):
    q, _ = incidence(rows)
    output = []
    for j, row in enumerate(rows):
        u, v, w = [(1 << (1 << (abs(l)-1))) ^ int(l < 0) for l in row]
        if native:
            y = 1 << (1 << (q+j))
            output.extend((product_poly(product_poly(1 ^ v, u), 1 ^ y),
                           product_poly(product_poly(1 ^ v, 1 ^ u), y),
                           product_poly(1 ^ w, 1 ^ y)))
        else:
            output.append(product_poly(product_poly(1 ^ u, 1 ^ v), 1 ^ w))
    return list(set(output))


def exact_closures():
    stats = Counter()
    rng = Random(30)
    for _ in range(12):
        rows = [tuple(l*(-1 if rng.getrandbits(1) else 1) for l in row)
                for row in [(1, 2, 3), (4, 5, 6)]]
        q, adj = incidence(rows)
        excluded = balls(adj, 11)
        for native in (False, True):
            v = len(adj) if native else q
            axioms = projected_axioms(rows, native)
            for degree in (3, 4):
                basis = quotient_closure(axioms, v, degree)
                for k in (1, 2):
                    augmented = dict(basis)
                    monomials = [sum(1 << x for x in group) for group in combinations(range(v), k)
                                 if all(y not in excluded[x] for x, y in combinations(group, 2))]
                    assert all(insert(1 << m, augmented) for m in monomials)
                    stats["independent monomials modulo exact closures"] += len(monomials)
                stats["bounded-degree closure dimensions summed"] += len(basis)
                stats["exact Boolean PC closures"] += 1
    for native in (False, True):
        v = 4 if native else 3
        rows = [(-1, -2, -3)]
        basis = quotient_closure(projected_axioms(rows, native), v, 3)
        support = 0b1011 if native else 0b111
        assert insert(1 << support, dict(basis)) == 0
        stats["nearby cubic monomials already derived"] += 1
    return stats


def packing_counts():
    stats = Counter()
    for v in (300, 500, 1000, 1600):
        for c in (2, 4, 7):
            h = c+2
            for k in range(1, v//(4*(h+1))+1):
                numerator = prod(v-j*c for j in range(k))
                denominator = factorial(k)*comb(v-h*(k+1)-1+k, k)
                assert numerator*v**k >= denominator*(v+k)**k
                stats["finite Braun dimension comparisons"] += 1
    return stats


def semantic_products():
    rng = Random(76)
    stats = Counter()
    for decorated, anchor, sign in product((False, True), range(2), (-1, 1)):
        names = 4+(13 if decorated else 10)
        def point(word):
            u = literal_truth(word, sign)
            return assemble_paths([(0, u, word >> 3, 1)], 3, word, decorated, anchor)
        offset = point(0)
        columns = [point(1 << j) ^ offset for j in range(4)]
        def pull(factor):
            phase, mask = factor
            new_mask = sum(((column & mask).bit_count() % 2) << j
                           for j, column in enumerate(columns))
            return phase ^ ((mask & offset).bit_count() % 2), new_mask
        def value(terms, x):
            return sum(all(b ^ ((m & x).bit_count() % 2) for b, m in term)
                       for term in terms) % 2
        for _ in range(32):
            terms = [tuple((rng.getrandbits(1), rng.getrandbits(names))
                           for _ in range(rng.randint(1, 3))) for _ in range(6)]
            left, right = terms[:2], terms[2:4]
            consequence = [t+terms[4] for t in left] + [t+terms[5] for t in right]
            native = (left, right, consequence)
            projected = [[[pull(f) for f in t] for t in line] for line in native]
            for word in range(16):
                values = [value(line, point(word)) for line in native]
                assert values == [value(line, word) for line in projected]
                assert values[0] or values[1] or not values[2]
                stats["semantic assignments through the actual affine section"] += 1
            stats["two-premise sum-of-products inferences"] += 1
    return stats


if __name__ == "__main__":
    print("Freed stars and signed finite differences", mixed_stars())
    print("Least closed spaces and nearby counterexamples", exact_closures())
    print("Ordered packings against the exact flat dimension", packing_counts())
    print("Projected semantic product proofs", semantic_products())
