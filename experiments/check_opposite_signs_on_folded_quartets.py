"""Actual 3S support, integer trimming and two opposite quartet targets on folded queries."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from balanced_pivot_degree_reduction import section_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, row_marks


def fiber_masks(projection):
    return [sum(1 << j for j, x in enumerate(projection) if x == k)
            for k in sorted(set(projection))]


def support(fibers, p, q):
    """The entries are (positive pair value, negative pair value, signed false set)."""
    colors = [{b: sum(1 << i for i, fiber in enumerate(fibers) if table & fiber == b*fiber)
               for b in range(2)} for table in (p, q)]
    all_left = (1 << len(fibers))-1
    result = []
    for a, b in product(range(2), repeat=2):
        left, right = colors[0][a], colors[1][b]
        if left | right != all_left:
            continue
        for s in range(1, all_left):
            if s & ~left == 0 and (all_left ^ s) & ~right == 0:
                result.append((a, b, s))
        assert sum(1 for aa, bb, _ in result if (a, b) == (aa, bb)) == 1 << (left & right).bit_count()
    return set(result)


def direct_support(fibers, p, q):
    result = set()
    full = sum(fibers)
    for s in range(1, (1 << len(fibers))-1):
        side = sum(t for i, t in enumerate(fibers) if (s >> i) & 1)
        for x, y in product(range(2), repeat=2):
            if ((p ^ (x*full)) & side) == side and ((q ^ (y*full)) & (full ^ side)) == full ^ side:
                result.add((1 ^ x, 1 ^ y, s))
    return result


def folded_census():
    counts = Counter()
    simultaneous = 0
    cases = 0
    for projection in ((0, 1, 2, 3), (0, 0, 1, 2), (0, 0, 0, 1, 1, 1, 1)):
        fibers = fiber_masks(projection)
        right = (1 << len(projection))-1
        for p, q in product(range(1, right), repeat=2):
            found = support(fibers, p, q)
            assert found == direct_support(fibers, p, q)
            assert len({1 ^ a ^ b for a, b, _ in found}) <= 1
            cases += 1
        if len(fibers) != 4:
            continue
        for i, j, k, l in combinations(range(0, 16, 2), 4):
            by_f = defaultdict(set)
            for p, q in ((i ^ j, k ^ l), (i ^ k, j ^ l), (i ^ l, j ^ k)):
                for a, b, s in support(fibers, p, q):
                    by_f[s].add(1 ^ a ^ b)
            signs = set().union(*by_f.values())
            counts[len(signs)] += 1
            simultaneous += any(len(values) == 2 for values in by_f.values())
    assert counts == {1: 46, 2: 24}
    return cases, counts, simultaneous



def actual_outer():
    # Proper 3CNF with five occurrences per variable and witness all ones.
    # The cyclic triples give degree three. Two partitions into triples supply the other two occurrences.
    size = 15
    rows = set()
    for i in range(size):
        rows.add(tuple(sorted((1+i, 1+(i+1) % size, 1+(i+3) % size))))
    for i in range(0, size, 3):
        rows.add((1+i, 2+i, 3+i))
        rows.add(tuple(sorted((1+i, 1+(i+4) % size, 1+(i+8) % size))))
    assert len(rows) == 25
    degree = Counter(v for row in rows for v in row)
    assert set(degree.values()) == {5} and len(degree) == size
    return tuple(sorted(rows))


def genuine_star():
    outer = actual_outer()
    assert outer and all(any(v > 0 for v in row) for row in outer)
    # The same proper clause in two distinct copies gives the genuine conditioned outer domain.
    domain = [(a, b) for a, b in product(range(1, 8), repeat=2)]
    projection = tuple((a & 1) + 2*(b & 1) for a, b in domain)
    full = (1 << len(projection))-1
    words = [sum(((w >> i) & 1) << j for j, i in enumerate(projection)) for w in (0, 2, 4, 10)]
    S = sum(1 << j for j, i in enumerate(projection) if (9 >> i) & 1)
    eps = F(1, 16)
    specs = []
    costs = []
    for (i, j), pos, side in [((0, 1), True, S), ((2, 3), False, full ^ S),
                               ((0, 2), True, S), ((1, 3), False, full ^ S)]:
        raw = words[i] ^ words[j]
        assert raw not in (0, full)
        value = int(raw & side == side)
        assert raw & side == value*side
        signs = (0, 1 ^ value)
        flips = raw ^ (signs[1]*full)
        assert flips & side == side
        k, total = (flips & (full ^ side)).bit_count(), (full ^ side).bit_count()
        probability = eps**k*(1-eps)**(total-k)
        assert probability >= eps**16*(1-eps)**25
        specs.append((i, j, *signs))
        costs.append((pos, k, total, probability))

    # Distinct copy indices agree for the four marked names in both different pairings.
    K = 64
    starts = {v+1: 1+K*v for v in range(4)}
    rows, roots = [], []
    tags = {}
    for pattern in range(2):
        positive, negative = specs[2*pattern:2*pattern+2]
        def pair(spec):
            a, b, sa, sb = spec
            return ((a+1)*(-1 if sa else 1), (b+1)*(-1 if sb else 1))
        selected = [pair(positive)]*15 + [pair(negative)]*15
        p = 4*K+1+pattern
        # Address equals the global pivot index for these two test stars.
        negative_slot = 15+pattern
        chosen = [None]*60
        for h, spec in ((0, positive), (negative_slot, negative)):
            chosen[2*h:2*h+2] = spec[:2]
        remaining = iter(range(4, 60))
        ids = [next(remaining) if item is None else item for item in chosen]
        star = tuple(section_rows(selected, ids, starts, p))
        assert len(star) == 30 and len({abs(v) for row in star for v in row[1:]}) == 60
        rows.extend(star)
        tags[p] = tuple(tuple(sorted(map(abs, star[i][1:]))) for i in (0, negative_slot))
        roots.append(p)
    assert row_marks(rows, compiled=True, designation=set(roots)) == tags
    probes = MarkedComparisons(rows, tags, set(roots))
    (m, s), (n, t) = probes.ordered
    assert m == n and s ^ t == 1
    sites = sorted({abs(v) for row in rows for v in row[1:]})
    printed_clauses = signed_rows = 0
    for k in range(len(domain)):
        ext = {v: (words[(v-1)//K] >> k) & 1 for v in sites}
        left = int(not ((S >> k) & 1))
        raw_word = ext | dict.fromkeys(roots, left)
        assert literal_score(rows, raw_word) == 0
        assert sum(probes.profile(raw_word).values()) == 1
        signed_rows += len(rows)
        for decorated in (False, True):
            _, _, blocks = print_native(rows, decorated)
            word = lift_named_word(rows, raw_word, decorated)
            flat = [c for block in blocks for c in block]
            assert literal_score(flat, word) == 0
            printed_clauses += len(flat)
    return [x[:3] for x in costs], tuple(sorted((s, t))), signed_rows, printed_clauses


def trimming_price():
    results = []
    for u in range(2, 6):
        R = 7**(u-2)
        for d in (16, 32, 64):
            e = F(1, d)
            A = e**(16*R)*(1-e)**(25*R)/(d*5**u)
            rho = A/10000
            deleted = e**(24*R)+2*rho
            assert e**(24*R) < A/1000
            assert 16*deleted < F(1, 50)*(1-rho)*A
            results.append((u, d))
    return len(results)


if __name__ == '__main__':
    print('Exact ordered support, unordered quartets, one common left table', folded_census(), flush=True)
    print('Real clause projection, opposite marks and complete signed scores', genuine_star(), flush=True)
    print('Relative weights and adversarial trimming', trimming_price())
