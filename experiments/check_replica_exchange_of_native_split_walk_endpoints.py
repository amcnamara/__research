"""Check two-copy exchange tests on actual prints, including the edit and rank bounds."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from random import Random

from check_correlated_endpoints_of_the_native_split_walk import canonical, margins, witnesses
from check_split_expander_inlet_histories import topology
from paired_core_counts_in_the_split_walk import PairedCoreTopology


def exchange_margins():
    gap = F(1, 2**22)
    per_edge = 20 * (F(1, 2**25) + F(1, 2**30))
    result = []
    for (name, positive, single, negative), x in zip(margins(), (F(1, 96), F(1, 312))):
        bounds = (
            positive - F(23, 20)*x*x - per_edge,
            F(23, 20)*x*x - x*(x + x*x/2) - 2*per_edge,
            F(5, 8)*x*x - negative - per_edge,
            single*single - F(5, 8)*x*x - 2*per_edge,
        )
        assert min(bounds) > gap
        result.append((name, min(bounds)))
    low_step, high_step = F(127, 512), F(129, 512)
    assert 27-F(1, 50)-2*high_step > F(2647, 100)
    assert 27+F(1, 50)+2*high_step < F(2753, 100)
    assert min(low_step - F(2753, 11200), F(2647, 10400)-high_step) > F(1, 512)
    assert (1-F(26, 100))/512**2 > F(1, 2**19)
    assert 2*gap*gap/20 > F(1, 2**48)
    return result


def native_pair_observations(model, graph):
    lanes = defaultdict(list)
    for key, positive, (a, b, *_) in witnesses(graph, model):
        donor, _ = graph.position[a]
        head, _ = graph.position[b]
        lanes[key].append((a-1, b-1, donor, head, int(positive)))
    return lanes


def walk(model, bits, steps, rng):
    word = bits.copy()
    visited_rows = 0
    for _ in range(steps):
        loss, choices = model.physical_choices(word)
        assert (loss, choices) == model.projected(word)
        visited_rows += len(model.printed)
        choice = rng.randrange(3*loss)
        for site, count in choices.items():
            choice -= count
            if choice < 0:
                if site is not None:
                    word[site-1] ^= 1
                break
    return word, visited_rows


def cut_checks():
    cuts = crossed = orientation_checks = protected = native = 0
    rng = Random(191854)
    for k in (4, 6, 12):
        model, _, _ = topology(k, 230+k)
        graph = PairedCoreTopology(model, k)
        lanes = native_pair_observations(model, graph)
        first, count = walk(model, canonical(model, k, rng), 4*k, rng)
        second, another = walk(model, canonical(model, k, rng), 4*k, rng)
        native += count+another
        edits = [set(rng.sample(range(2*k), 2)) for _ in range(2)]
        edited = [word.copy() for word in (first, second)]
        for word, changed in zip(edited, edits):
            for i in changed:
                for v in graph.names[i]:
                    word[v-1] = rng.randrange(2)
        all_sites = (1 << (2*k))-1
        masks = range(all_sites+1) if k <= 6 else (rng.getrandbits(2*k) for _ in range(256))
        for mask in masks:
            left_size = mask.bit_count()
            if not k <= 2*left_size <= 3*k:
                continue
            cuts += 1
            mixed = first.copy()
            altered = edited[0].copy()
            for i, names in enumerate(graph.names):
                if not mask >> i & 1:
                    for v in names:
                        mixed[v-1] = second[v-1]
                        altered[v-1] = edited[1][v-1]
            counts = []
            for edges in lanes.values():
                selected = [e for e in edges if ((mask >> e[2]) ^ (mask >> e[3])) & 1]
                counts.append(len(selected))
                before = after = 0
                for a, b, tail, head, sign in selected:
                    donor_copy = 0 if mask >> tail & 1 else 1
                    obs = (mixed[a] == sign) * mixed[b]
                    assert obs == ((first, second)[donor_copy][a] == sign) * (second, first)[donor_copy][b]
                    before += obs
                    after += (altered[a] == sign) * altered[b]
                    orientation_checks += 1
                assert abs(after-before) <= sum(map(len, edits))
                protected += 1
            assert 5*sum(counts) >= 2*min(left_size, 2*k-left_size)
            assert 20*max(counts) >= k
            crossed += max(counts)
    return cuts, crossed, orientation_checks, protected, native


def literal_endpoint(k):
    """Exact joint law on four selected cross-shore pairs after floor(k/4) updates."""
    model, _, _ = topology(k, 512+k)
    graph = PairedCoreTopology(model, k)
    chosen = [edges[-1] for edges in native_pair_observations(model, graph).values()]
    position = {}
    for j, (a, b, tail, head, _) in enumerate(chosen):
        position[a+1] = 1 << (j + 4*(tail >= k))
        position[b+1] = 1 << (j + 4*(head >= k))
    assert len(position) == 8
    initial = canonical(model, k, Random(632+k))
    outcomes = Counter()
    native = 0

    def visit(word, mask, steps, mass):
        nonlocal native
        loss, choices = model.physical_choices(word)
        assert (loss, choices) == model.projected(word)
        native += len(model.printed)
        for site, rate in choices.items():
            nxt = mask ^ position.get(site, 0)
            weight = mass * F(rate, 3*loss)
            if steps == 1:
                outcomes[nxt] += weight
            else:
                if site is not None:
                    word[site-1] ^= 1
                visit(word, nxt, steps-1, weight)
                if site is not None:
                    word[site-1] ^= 1

    visit(initial, 0, k//4, F(1))
    assert sum(outcomes.values()) == 1
    return [[outcomes[i+16*j] for j in range(16)] for i in range(16)], native


def fourth_power(rows):
    cols = list(zip(*rows))
    gram = sum(sum(a*b for a, b in zip(left, right))**2 for left in rows for right in rows)
    swapped = sum(left[i]*right[j]*left[j]*right[i]
                  for left in rows for right in rows
                  for i, j in product(range(len(cols)), repeat=2))
    assert gram == swapped
    return gram


def sqrt_floor(q, scale):
    return isqrt(scale*scale*q.numerator//q.denominator)


def literal_purities():
    scale = 2**84
    result = []
    for k in (4, 8):
        law, native = literal_endpoint(k)
        lower = [[sqrt_floor(q, scale) for q in row] for row in law]
        upper = [[t+int(q*scale**2 != t*t) for q, t in zip(row, lo)] for row, lo in zip(law, lower)]
        low, high = (F(fourth_power(matrix), scale**4) for matrix in (lower, upper))
        assert low <= high < 1 and high-low < F(1, 2**65)
        floor_lo, floor_hi = int((1-high)*10**12), int((1-low)*10**12)
        assert floor_lo == floor_hi
        result.append((k, sum(q>0 for row in law for q in row), floor_lo, native))
    return result


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * row[0] * determinant([x[1:] for j, x in enumerate(rows) if j != i])
               for i, row in enumerate(rows))


def signed_row_domination():
    rng = Random(41280)
    bounds = negative = matrices = 0
    for rank in (1, 2, 3, 4):
        for _ in range(8):
            rows = []
            for _ in range(7):
                coefs = [4000] + [rng.randrange(-5, 6) for _ in range(rank-1)]
                word = [sum(c*j**i for i, c in enumerate(coefs)) for j in range(8)]
                assert min(word) > 0
                rows.append([F(p, sum(word)) for p in word])
            square = [[q for q in row[:rank]] for row in rows]
            base = max(combinations(range(len(rows)), rank),
                       key=lambda ids: abs(determinant([square[i] for i in ids])))
            selected = [square[i] for i in base]
            denom = determinant(selected)
            assert denom
            for row, projected in zip(rows, square):
                coeff = [determinant(selected[:i]+[projected]+selected[i+1:])/denom for i in range(rank)]
                assert max(map(abs, coeff)) <= 1
                negative += sum(c < 0 for c in coeff)
                for j in range(8):
                    assert row[j] == sum(c*rows[i][j] for c, i in zip(coeff, base))
                    assert row[j] <= sum(rows[i][j] for i in base)
                    bounds += 1
            matrices += 1
    assert negative
    return matrices, bounds, negative


def reverse_edits():
    rng = Random(90254)
    scale = 2**80
    count = 0
    for _ in range(64):
        sizes = [rng.randint(1, 512) for _ in range(16)]
        p = [F(s, sum(sizes)) for s in sizes]
        pairs = Counter()
        for old in range(16):
            for flip in (0, 1, 2, 4, 8):
                pairs[old, old ^ flip] = rng.randrange(1, 17)
        total = sum(pairs.values())
        q = [F(sum(n for (x, _), n in pairs.items() if x == i), total) for i in range(16)]
        qnew = [F(sum(n for (_, y), n in pairs.items() if y == i), total) for i in range(16)]
        reversed_target = [sum(p[y]*n/(total*qnew[y]) for (x, y), n in pairs.items() if x == i)
                           for i in range(16)]
        assert sum(reversed_target) == 1
        before = sum(sqrt_floor(a*b, scale)+1 for a, b in zip(p, qnew))
        after = sum(sqrt_floor(a*b, scale) for a, b in zip(reversed_target, q))
        assert before < after
        count += len(pairs)
    return count


if __name__ == "__main__":
    print("clock and registered-step minimum swap margins", exchange_margins(), flush=True)
    print("balanced cuts, edges in strongest lanes, mixed pair reads, edit bounds, native rows", cut_checks(), flush=True)
    print("sites per shore, positive atoms, floor(10^12 times purity deficit), native rows", literal_purities(), flush=True)
    print("ordinary-rank tables, domination bounds and negative coefficients", signed_row_domination(), flush=True)
    print("one-site edit couplings checked under posterior reversal", reverse_edits(), flush=True)
