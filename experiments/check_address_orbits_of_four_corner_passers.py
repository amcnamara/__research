"""Score eight-address four-corner words and measure their actual translation orbits."""

from collections import Counter
from fractions import Fraction
from math import comb

from affine_product_side_search import bit_rank, solve_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from counting_logic_through_reference_hubs import expand_base


def row_masks(base):
    return tuple((sum(1 << (v-1) for v in sites), rhs) for sites, rhs in base)


def opposite_sites(word, n):
    first = sum(((word >> (2*i)) & 1) << i for i in range(n))
    second = sum(((word >> (2*i+1)) & 1) << i for i in range(n))
    return first, first ^ second


def ordinary_price(equations, first, opposite):
    inactive = wrong = 0
    for mask, rhs in equations:
        if mask & ~opposite:
            inactive += 1
        elif ((mask & first).bit_count() % 2) != rhs:
            wrong += 1
    return 4*inactive + 8*wrong


def address_name(site, translation):
    return 1+((site-1) ^ ((translation >> ((site-1)//2)) & 1))


def translated_word(word, names):
    return sum(((word >> i) & 1) << (image-1) for i, image in enumerate(names))


def minimum_orbit(equations, basis, n):
    """The formula for a homogeneous base, independently of the printed-word search."""
    ranks = []
    for sites in range(1 << n):
        if 4*sum((mask & ~sites) == 0 for mask, _ in equations) > len(equations):
            ranks.append(len(bit_rank(g & sites for g in basis)))
    return min(ranks)


def exhaustive(base):
    equations = row_masks(base)
    n = max(mask.bit_length() for mask, _ in equations)
    clauses = expand_base(base)
    assert Counter(clauses) == Counter(expand_base(base, align_addresses=True))
    masks = literal_masks(clauses)
    assert len(clauses) == 32*len(equations)
    _, basis = solve_rows([(mask, 0) for mask, _ in equations], n)
    basis = tuple(g for g in basis if g)
    elements = [g for g in range(1 << n)
                if all((mask & g).bit_count() % 2 == 0 for mask, _ in equations)]
    assert len(elements) == 1 << len(basis)
    permutations = [tuple(address_name(v, g) for v in range(1, 2*n+1)) for g in elements]
    clause_counts = Counter(clauses)
    for permutation in permutations:
        transformed = Counter(tuple(permutation[abs(v)-1] * (1 if v > 0 else -1) for v in row)
                              for row in clauses)
        assert transformed == clause_counts
    ranks = {}
    visited = set()
    minimum = perfect = None
    for word in range(1 << (2*n)):
        first, sites = opposite_sites(word, n)
        if sites not in ranks:
            ranks[sites] = len(bit_rank(g & sites for g in basis))
        literal = loss(masks, word)
        assert literal == ordinary_price(equations, first, sites)
        if word not in visited:
            orbit = {translated_word(word, image) for image in permutations}
            assert not visited.intersection(orbit) and len(orbit) == 1 << ranks[sites]
            visited.update(orbit)
            if literal < 3*len(equations):
                minimum = ranks[sites] if minimum is None else min(minimum, ranks[sites])
            if literal == 0:
                perfect = ranks[sites] if perfect is None else min(perfect, ranks[sites])
    assert len(visited) == 1 << (2*n)
    if all(rhs == 0 for _, rhs in equations):
        assert minimum == minimum_orbit(equations, basis, n)
        assert perfect == len(basis)
    return len(clauses), len(visited), len(permutations), minimum, perfect


def common_c(t):
    return [((2*i+1, 2*i+2, 2*t+1), 0) for i in range(t)]


def large_star(t):
    base = common_c(t)
    equations = row_masks(base)
    n = 2*t+1
    _, full_basis = solve_rows(equations, n)
    basis = [g for g in full_basis if g]
    # Restrict successively to C and k complete private pairs, then also an
    # unmatched private site. Any k fully contained rows give the first rank.
    c = 1 << (n-1)
    k_min = t//4+1
    for k in sorted({0, 1, t//4, k_min, t//2, t}):
        sites = c | ((1 << (2*k))-1)
        assert len(bit_rank(g & sites for g in basis)) == k+1
        assert sum((mask & ~sites) == 0 for mask, _ in equations) == k
        if k < t:
            assert len(bit_rank(g & (sites | (1 << (2*k))) for g in basis)) == k+2
        assert (ordinary_price(equations, 0, sites) < 3*t) == (k >= k_min)
    clauses = expand_base(base)
    masks = literal_masks(clauses)
    sites = c | ((1 << (2*k_min))-1)
    passer = sum(((sites >> i) & 1) << (2*i+1) for i in range(n))
    perfect = sum(1 << (2*i+1) for i in range(n))
    assert loss(masks, passer) == 4*(t-k_min) and loss(masks, perfect) == 0
    assert len(basis) == t+1
    return len(clauses), k_min+1, len(basis)


def subgroup_orbits(t):
    """Explicit translations and adjacent petal swaps on the entire doubled bit cube."""
    base = common_c(t)
    n = 2*t+1
    equations = row_masks(base)
    clauses = expand_base(base)
    masks = literal_masks(clauses)
    _, basis = solve_rows(equations, n)
    generators = [tuple(address_name(v, g) for v in range(1, 2*n+1)) for g in basis if g]
    for i in range(t-1):
        perm = list(range(1, 2*n+1))
        left = 4*i
        perm[left:left+8] = perm[left+4:left+8] + perm[left:left+4]
        generators.append(tuple(perm))
    for perm in generators:
        moved = [tuple(perm[abs(lit)-1] * (1 if lit > 0 else -1) for lit in row) for row in clauses]
        assert Counter(moved) == Counter(clauses)
    visited = set()
    best = None
    for root in range(1 << (2*n)):
        if root in visited:
            continue
        queue = [root]
        visited.add(root)
        for word in queue:
            for perm in generators:
                other = translated_word(word, perm)
                if other not in visited:
                    visited.add(other)
                    queue.append(other)
        if loss(masks, root) < 3*t:
            best = len(queue) if best is None else min(best, len(queue))
    k = t//4+1
    assert best == 2*min(2**k*comb(t, k), 2**t)
    return best


def endpoint_checks():
    exceptions = []
    for t in range(1, 258):
        k = t//4+1
        sizes = [2**j*comb(t, j) for j in range(k, t+1)]
        assert all(x*x >= left*right for left, x, right in zip(sizes, sizes[1:], sizes[2:]))
        assert min(sizes) == min(sizes[0], sizes[-1])
        if sizes[0] < sizes[-1]:
            exceptions.append(t)
        if t >= 32:
            assert 2*min(sizes) == 2**(t+1)
    assert exceptions == [3, 6, 7, 10, 11, 14, 15, 19, 23, 27, 31]
    # For t=4q+r and k=q+1, the lower endpoint ratio divided by 2^t
    # increases on replacing q by q+1 exactly when numerator > denominator
    # below. Expand in q-8 so positive coefficients certify every q >= 8.
    def coefficients(factors):
        poly = [1]
        for slope, constant in factors:
            out = [0]*(len(poly)+1)
            for i, value in enumerate(poly):
                out[i] += value*constant
                out[i+1] += value*slope
            poly = out
        return poly
    for r in range(4):
        numerator = coefficients([(4, 32+r+i) for i in (1, 2, 3, 4)])
        denominator = coefficients([(1, 10), *((3, 24+r+i) for i in (0, 1, 2))])
        assert all(a > 8*b for a, b in zip(numerator, denominator))
    return exceptions


def tv_subsets(t):
    base = common_c(t)
    equations = row_masks(base)
    n = 2*t+1
    shifts = [g for g in range(1 << n)
              if all((g & mask).bit_count() % 2 == 0 for mask, _ in equations)]
    permutations = [tuple(address_name(v, g) for v in range(1, 2*n+1)) for g in shifts]
    word = sum(1 << (2*i+1) for i in range(n))
    orbit = sorted({translated_word(word, perm) for perm in permutations})
    assert len(orbit) == len(shifts) == 2**(t+1)
    for subset_bits in range(1, 1 << len(orbit)):
        subset = {w for i, w in enumerate(orbit) if (subset_bits >> i) & 1}
        total_variation = Fraction()
        coverage = Counter()
        for perm in permutations:
            moved = {translated_word(w, perm) for w in subset}
            total_variation += Fraction(len(subset ^ moved), 2*len(subset))
            coverage.update(moved)
        assert set(coverage) == set(orbit) and set(coverage.values()) == {len(subset)}
        assert total_variation/len(permutations) == 1-Fraction(len(subset), len(orbit))
    return (1 << len(orbit))-1


if __name__ == "__main__":
    for t in (1, 2, 3):
        result = exhaustive(common_c(t))
        assert result[-2:] == (t//4+2, t+1)
        print("shared-C signed rows, words, explicit translations, pass/perfect log orbits",
              t, *result, flush=True)
    other = [
        [((1, 2, i), 0) for i in (3, 4, 5, 6)],
        [((1, 2, 3), 0), ((1, 4, 5), 0), ((6, 2, 5), 0), ((6, 4, 3), 0)],
        [((1, 2, 3), 0), ((1, 4, 5), 1), ((6, 2, 5), 0), ((6, 4, 3), 0)],
    ]
    for base in other:
        print("additional homogeneous and signed controls", exhaustive(base))
    for t in (4, 5, 16, 33, 128, 257):
        print("large shared-C signed rows and certified log orbits", t, *large_star(t))
    print("translation and petal-swap subgroup minima", [subgroup_orbits(t) for t in (1, 2, 3, 4)])
    print("strict lower-endpoint wins up to 257", endpoint_checks())
    print("every nonempty perfect-orbit subset and its translated TV", [tv_subsets(t) for t in (1, 2)])
