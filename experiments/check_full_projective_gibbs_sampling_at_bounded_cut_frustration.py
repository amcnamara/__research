"""Check the exact cut/projection identity, endpoint templates, normalized atoms and native draws."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks
from check_scored_marker_broadcast import one_clause_histograms
from check_full_projective_laws_from_recovered_bipartite_cut_graphs import real_cut_graph
from check_programming_cuts_with_projective_point_pins import complete_histogram
from check_recovering_signed_five_row_paths import canonical_rows, scramble
from check_sampling_signed_projective_line_quartets import Choices
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from estimating_full_projective_means_from_the_weak_pair_table import energy_census
from full_projective_gibbs_sampling_at_bounded_cut_frustration import (
    FrustratedClusterLaw, FrustratedNativeGenerator, native_ground_factors,
)
from programming_cuts_with_projective_point_pins import PinnedCut, sidon_names
from projective_line_native_profiles import ProjectiveLines
from recovering_the_cut_graph_from_unpinned_projective_signs import RecoveredCutGraph


TRIANGLE = [(0, 1), (1, 2), (0, 2)]
BOWTIE = TRIANGLE + [(0, 3), (3, 4), (0, 4)]


def printed_pair_fixture(q, edges, length, dimension, seed):
    rng = Random(seed)
    g = ProjectiveLines(dimension)
    high = g.order // 2
    groups = [tuple(high + length * a + h for h in range(length)) for a in sidon_names(q)]
    owner = {a: i for i, group in enumerate(groups) for a in group}
    edges = set(edges)
    modes = {}
    for i in range(q):
        absent = [j for j in range(q) if i != j and tuple(sorted((i, j))) not in edges]
        modes.update({(i, j): k + 1 for k, j in enumerate(absent)})
        assert len(absent) < length
    def sign(a, b):
        i, j = owner[a], owner[b]
        if i == j:
            return 0
        if tuple(sorted((i, j))) in edges:
            return 1
        return (((a % length) & modes[i, j]).bit_count() ^ ((b % length) & modes[j, i]).bit_count()) % 2
    errors = {g.line_index(a, b) for a, b in combinations(owner, 2) if sign(a, b)}
    deg = Counter(a for e in errors for a in g.lines[e] if a not in owner)
    for a in owner:
        choices = [(b, a ^ b) for b in range(1, g.order) if b < (a ^ b) and b not in owner and a ^ b not in owner]
        rng.shuffle(choices)
        choices.sort(key=lambda pair: (max(deg[b] for b in pair), sum(deg[b] for b in pair)))
        for b, c in choices[:(g.order // 2 - len(owner)) // 2]:
            errors.add(g.line_index(a, b))
            deg.update((b, c))
    signs = sum(1 << i for i in errors) ^ g.syndrome(rng.getrandbits(g.points))
    return g, signs


def owner(law, word):
    graph = law.graph
    relative = word ^ graph.base
    bits = tuple(int(2 * (relative & mask).bit_count() > graph.length) for mask in graph.group_masks)
    uncut = tuple(e for e, (i, j) in enumerate(graph.edges) if bits[i] == bits[j])
    base, extras = uncut[:law.f], uncut[law.f:]
    chart = law.chart(base, extras)
    root = bits[0] ^ chart.majority[0]
    slot = sum((2 * (relative & mask).bit_count() > mask.bit_count()) << i for i, mask in enumerate(chart.cells))
    template = graph.point_word(bits) ^ graph.base
    for i, mask in enumerate(chart.cells):
        template = (template | mask) if (slot >> i) & 1 else (template & ~mask)
    defects = word ^ graph.base ^ template
    assert law.candidate(chart, root, slot, defects) == word
    return chart, base, extras, root, slot, defects


def decomposition(law, word):
    graph = law.graph
    relative = word ^ graph.base
    length = graph.length
    spins = {a: 1 - 2 * ((relative >> (a - 1)) & 1) for a in graph.model.weak}
    means = [Q(sum(spins[a] for a in group), length) for group in graph.groups]
    expected = sum((1 + means[i] * means[j]) / 2 for i, j in graph.edges)
    slack = [1 - mu**2 for mu in means]
    mismatch = 0
    for i, j in combinations(range(len(means)), 2):
        if (i, j) in graph.edges:
            continue
        left, right = graph.groups[i], graph.groups[j]
        corner = 1 - 2 * law.pair_bit(left[0], right[0])
        u = Q(sum(spins[a] * (1 - 2 * law.pair_bit(a, right[0])) for a in left), length)
        v = Q(sum(spins[b] * (1 - 2 * law.pair_bit(left[0], b)) * corner for b in right), length)
        slack[i] -= u**2
        slack[j] -= v**2
        mismatch += (u - v)**2
    assert min(slack) >= 0 and expected >= law.f
    s = sum(slack) + mismatch
    assert Q(law.loss(word) - law.minimum, length**2) == expected - law.f + s / 4
    return expected - law.f, s


def atomic_check(graph, limit=None):
    law = FrustratedClusterLaw(graph)
    rng = Random(88431)
    k = len(graph.model.weak)
    histogram = Counter()
    if limit is None:
        masks = range(1 << k)
    else:
        masks = [rng.getrandbits(k) for _ in range(limit)]
    accepted = zero = 0
    for i, mask in enumerate(masks):
        word = law.table.port_word(mask)
        chart, base, extras, root, slot, errors = owner(law, word)
        loss = law.loss(word) - law.minimum
        if i % 7 == 0:
            assert graph.model.loss(word) == law.loss(word)
        d, slack = decomposition(law, word)
        assert loss * law.divisor >= graph.length * errors.bit_count() + graph.length**2 * len(extras)
        if extras:
            assert d >= Q(1, 1 << min(len(graph.groups), 2 * law.f + 2))
        else:
            active = {j for e in base for j in graph.edges[e]}
            out = sum(1 - abs(Q(sum(1 - 2 * (((word ^ graph.base) >> (a - 1)) & 1)
                                    for a in graph.groups[j]), graph.length))
                      for j in range(len(graph.groups)) if j not in active)
            assert out <= (4 << len(active)) * d
            assert Q(errors.bit_count(), graph.length) <= slack + Q(5, 2) * out
        if i % 7 == 0:
            decisions = [law.bases.index(base)]
            decisions += [int(e not in extras) for e in range(law.edge_count) if e not in base]
            decisions += [root, slot] + [1 - ((errors >> (a - 1)) & 1) for a in graph.model.weak]
            assert law.trial(Choices(decisions)) == (word ^ graph.model.center)
            accepted += 1
        if not errors and not extras:
            zero += 1
        histogram[loss] += 1
    ground, hot = law.zero_states
    assert len(set(ground)) == len(ground) and all(graph.model.loss(graph.model.center ^ w) == law.minimum for w in ground)
    if limit is None:
        assert len(ground) == histogram[0] and zero == len(ground) + len(hot)
        exact = sum(n * graph.model.ratio**e for e, n in histogram.items())
        estimate = law.relative_sum(Q(1, 1000))
        assert estimate <= exact <= Q(1001, 1000) * estimate
        assert law.support_census(law.moves) == histogram
    return law, (len(masks), accepted, len(ground), len(hot), law.slots)


def bowtie():
    cut = PinnedCut(5, BOWTIE)
    bits = (0, 0, 1, 0, 1)
    old = cut.coherent(bits)
    word = old
    for i in (1, 3):
        for j, a in enumerate(cut.groups[i]):
            word ^= (((1 ^ 3) & (j // 2)).bit_count() % 2) << (a - 1)
    assert (old ^ word).bit_count() == 16
    assert cut.loss(word) == cut.loss(old) == cut.baseline_loss - 4 * cut.length**2 == 20928
    g, signs = printed_pair_fixture(5, BOWTIE, 4, 10, 104911)
    graph = RecoveredCutGraph(g, signs, Q(1, 1 << 5000))
    law, checks = atomic_check(graph, 1200)
    ground, hot = law.zero_states
    assert law.f == 2 and len(ground) > 2 * len(law.optimal) and hot
    hist, _, best = energy_census(law.model, law.model.weak, law.model.center)
    assert best == law.minimum and hist[best] == len(ground) == 34
    assert sum(hist.values()) == 1 << 20
    assert law.relative_sum(Q(1, 100)) == len(ground)
    rng = Random(361)
    draws = [law.sample(rng) for _ in range(96)]
    incoherent = sum(any((w ^ law.model.center ^ graph.base) & mask not in (0, mask)
                         for mask in graph.group_masks) for w in draws)
    assert incoherent and all(law.loss(w ^ law.model.center) == law.minimum for w in draws)
    return checks, len(law.optimal), sum(hist.values()), incoherent


def original_triangle():
    r = Q(1, 1 << 512)
    graph = real_cut_graph(3, TRIANGLE, r)
    law = FrustratedClusterLaw(graph, budget=1)
    assert law.slots == 1 and law.f == 1 and law.minimum == 12144
    cut = PinnedCut(3, TRIANGLE)
    hist = complete_histogram(cut)
    assert sum(hist.values()) == 1 << 24
    full = sum(n * r**(e - min(hist)) for e, n in hist.items())
    estimate = law.relative_sum(Q(1, 100))
    assert estimate == 6 <= full <= estimate * Q(101, 100)
    rng = Random(1514)
    draws = [graph.model.sample_with(law.sample, rng) for _ in range(12)]
    assert all(graph.model.loss(w) == 12144 for w in draws)
    return graph.model.g.points, sum(hist.values()), len(law.optimal), len(draws)


def growing_bowties():
    results = []
    for q in (5, 6, 7):
        path = ([0] + list(range(5, q)))
        cut = PinnedCut(q, BOWTIE + list(zip(path, path[1:])))
        minimum = cut.baseline_loss - (len(cut.edges) - 2) * cut.length**2
        coherent = {cut.coherent(bits) for bits in product((0, 1), repeat=q)
                    if cut.cut_size(bits) == len(cut.edges) - 2}
        assert len(coherent) == 18 and all(cut.loss(word) == minimum for word in coherent)
        paired = set()
        controls = 0
        for i, j, center, sign in product((1, 2), (3, 4), (0, 1), (0, 1)):
            bits = [1 ^ center] * q
            bits[0] = center
            for distance, site in enumerate(path):
                bits[site] = center ^ (distance % 2)
            word = cut.coherent(bits)
            for vertex in (i, j):
                for h, a in enumerate(cut.groups[vertex]):
                    flip = bits[vertex] ^ sign ^ (((i ^ j) & (h // 2)).bit_count() % 2)
                    word ^= flip << (a - 1)
            assert cut.loss(word) == minimum
            paired.add(word)
            # Reversing just one matched factor or making just one endpoint coherent costs strictly.
            mask = sum(1 << (a - 1) for a in cut.groups[i])
            assert cut.loss(word ^ mask) > minimum and cut.loss(word & ~mask) > minimum
            controls += 2
        assert len(paired) == 16 and coherent.isdisjoint(paired)
        results.append((q, minimum, len(coherent), len(paired), controls))
    return results


def physical(g, signs, *, generator=FrustratedNativeGenerator, options=None):
    rng = Random(401)
    options = {"budget": 1} if options is None else options
    results = []
    for joined in (False, True):
        rows = join_signed_blocks(g, signs, rng) if joined else g.raw_rows(signs)
        for decorated in (False, True):
            if joined:
                model = generator.joined(ProjectivePortSource(rows, decorated), **options)
                n = len(rows) * (25 if decorated else 19)
                def score(word):
                    return direct_loss(canonical_rows(rows, decorated), word)
            else:
                printed, _ = scramble(rows, decorated, rng)
                model = generator.from_printed(printed, joined=False, **options)
                n = len(printed)
                def score(word):
                    return direct_loss(printed, word)
            weak = model.weak
            optimum = (7 if joined else 1) * weak.minimum
            word = model.sample_exact(rng)
            assert score(word) == score(model.minimum_word()) == optimum
            roots = weak.ground_count
            factors = model.partition_factors(Q(1, 100))
            assert factors[0][1] == 1 and 2 * g.order * roots <= factors[0][0] <= 2 * g.order * roots * Q(101, 100)
            assert factors[1] == (model.ratio, weak.minimum)
            tables = one_clause_histograms(decorated)
            coeff = [tables[(1 << j) - 1][min(tables[(1 << j) - 1])] for j in range(4)]
            good, bad = coeff[1]**3 * coeff[3], coeff[0] * coeff[2]**3
            if joined:
                inner = ProjectiveLines(4)
                h = [Counter(inner.syndrome(8 * x + b).bit_count() for x in range(1 << 12)) for b in (0, 1)]
                assert [(min(p), p[min(p)]) for p in h] == [(0, 4), (7, 12)]
                good, bad = h[0][0] * good**35, h[1][7] * good**28 * bad**7
            assert native_ground_factors(weak, decorated, joined=joined) == (
                (2 * g.order * roots, 1), (good, len(g.lines) - weak.minimum), (bad, weak.minimum))
            results.append((n, len(word), optimum))
    return results, 2 * sum(r[0] for r in results)


if __name__ == "__main__":
    g, signs = printed_pair_fixture(3, TRIANGLE, 2, 7, 18)
    graph = RecoveredCutGraph(g, signs, Q(1, 4))
    print("complete frustrated weak words, scripted atoms and template counts", atomic_check(graph)[1], flush=True)
    print("two uncut edges, literal noncoherent optimum and observed noncoherent weak draws", bowtie(), flush=True)
    print("genuine zero-pin triangle, histogram population, optimum edge sets, full outer draws", original_triangle(), flush=True)
    print("growing bowtie paths, original core minima, coherent and paired states, rejected mode changes",
          growing_bowties(), flush=True)
    print("whole native row counts, full word sizes and scores, total literal checks", physical(g, signs), flush=True)
