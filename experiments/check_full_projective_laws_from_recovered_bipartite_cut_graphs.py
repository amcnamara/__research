"""Check every weak atom, the component-root multiplicities, and full physical draws."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks
from check_recovering_signed_five_row_paths import canonical_rows, scramble
from check_sampling_signed_projective_line_quartets import Choices
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from full_projective_laws_from_recovered_bipartite_cut_graphs import BipartiteClusterLaw, BipartiteNativeGenerator
from programming_cuts_with_projective_point_pins import PinnedCut, sidon_names
from projective_line_native_profiles import ProjectiveLines
from recovering_the_cut_graph_from_unpinned_projective_signs import RecoveredCutGraph
from removing_all_pins_from_a_projective_cut_source import ExteriorProjectivePrint


def disconnected_graph():
    rng = Random(555)
    g = ProjectiveLines(9)
    groups = [tuple(256 + 4 * v + t for t in range(4)) for v in sidon_names(4)]
    owner = {a: i for i, group in enumerate(groups) for a in group}
    def wanted(a, b):
        i, j = sorted((owner[a], owner[b]))
        if i == j:
            return 1
        if (i, j) in ((0, 1), (2, 3)):
            return -1
        return 1 - 2 * ((((i ^ j) & ((a ^ b) % 4)).bit_count()) % 2)
    errors = {g.line_index(a, b) for a, b in combinations(owner, 2) if wanted(a, b) < 0}
    for a in owner:
        single = [g.line_index(a, b) for b in range(1, g.order)
                  if b < (a ^ b) and b not in owner and (a ^ b) not in owner]
        errors.update(rng.sample(single, (g.order // 2 - len(owner)) // 2))
    signs = sum(1 << e for e in errors) ^ g.syndrome(rng.getrandbits(g.points))
    graph = RecoveredCutGraph(g, signs, Q(1, 4096))
    assert len(graph.edges) == 2 and all(len(neighbors) == 1 for neighbors in graph.adj)
    assert graph.model.switch() is None
    return graph


def all_weak_atoms(graph):
    law = BipartiteClusterLaw(graph)
    m = graph.model
    patterns = {}
    for root in range(1 << law.components):
        for walls in range(1 << law.forest_size):
            word = law.candidate(root, walls, 0)
            key = tuple(int(bool((graph.base ^ word) & mask)) for mask in graph.group_masks)
            assert key not in patterns
            patterns[key] = root, walls
    counts = Counter()
    by_support = defaultdict(Counter)
    checks = 0
    for trial in range(1 << len(m.weak)):
        edits = sum(((trial >> i) & 1) << (a - 1) for i, a in enumerate(m.weak))
        owners = tuple(int(2 * (edits & mask).bit_count() > graph.length) for mask in graph.group_masks)
        root, walls = patterns[owners]
        word = graph.base ^ edits
        defects = graph.point_word(owners) ^ word
        assert law.candidate(root, walls, defects) == word
        j, w = defects.bit_count(), walls.bit_count()
        energy = m.loss(word) - law.minimum
        assert 4 * energy >= graph.length * j + graph.length**2 * w
        counts[energy] += 1
        if j + w <= 3:
            support = tuple([i for i in range(law.forest_size) if walls >> i & 1] +
                            [law.forest_size + i for i, a in enumerate(m.weak) if defects >> (a - 1) & 1])
            by_support[support][energy] += 1
        if trial % max(1, (1 << len(m.weak)) // 320) == 0:
            probability = law.ratio**energy * law.wall_den**w * law.copy_den**j
            assert 0 < probability <= 1
            decisions = [root] + [1 - (walls >> i & 1) for i in range(law.forest_size)]
            decisions += [1 - (defects >> (a - 1) & 1) for a in m.weak]
            assert law.trial(Choices(decisions)) == word ^ m.center
            assert probability / law.wall_den**w / law.copy_den**j == law.ratio**energy
            checks += 1
    assert counts[0] == 1 << law.components
    for size in range(4):
        for support in combinations(range(law.moves), size):
            assert law.support_counts(support) == by_support[support]
    exact = sum(n * law.ratio**e for e, n in counts.items())
    for epsilon in (Q(1, 100), Q(1, 10**10)):
        estimate = law.relative_sum(epsilon)
        assert estimate <= exact <= (1 + epsilon) * estimate
    if law.components > 1:
        assert any(len(v) > 1 for s, v in by_support.items() if len(s) == 2)
        assert law.relative_sum(Q(1, 10**10)) < exact
    else:
        assert exact == Q(4297071875, 2147483648)
    return sum(counts.values()), checks, len(by_support), len(counts)


def real_cut_graph(q, edges, ratio):
    cut = PinnedCut(q, edges)
    source = ExteriorProjectivePrint(cut.geometry, cut.pins)
    g = ProjectiveLines(source.order.bit_length() - 1)
    data = bytearray((len(g.lines) + 7) // 8)
    for i, (_, bit) in enumerate(source.signed_lines()):
        if bit:
            data[i // 8] |= 1 << (i % 8)
    signs = int.from_bytes(data, "little") ^ g.syndrome(Random(616).getrandbits(g.points))
    return RecoveredCutGraph(g, signs, ratio)


def actual_path():
    graph = real_cut_graph(3, [(0, 1), (1, 2)], Q(1, 256))
    law = BipartiteClusterLaw(graph)
    assert law.minimum == 12096 and graph.model.switch() is None
    assert law.relative_sum(Q(1, 100)) == 2
    rng = Random(11008)
    draws = [graph.model.sample_with(law.sample, rng) for _ in range(12)]
    assert len(set(draws)) > 1 and all(graph.model.loss(w) == 12096 for w in draws)
    return graph.model.g.points, len(graph.model.weak), law.minimum, len(draws)


def matchings(vertices):
    if not vertices:
        yield []
        return
    i, *rest = vertices
    for pairs in matchings(rest):
        yield [(i, i)] + pairs
    for index, j in enumerate(rest):
        for pairs in matchings(rest[:index] + rest[index + 1:]):
            yield [(i, j)] + pairs


def edgeless_minima():
    q = 4
    cut = PinnedCut(q, [])
    modes = set()
    matching_counts = Counter()
    for pairs in matchings(list(range(q))):
        for signs in product((0, 1), repeat=len(pairs)):
            word = cut.baseline
            for (i, j), sign in zip(pairs, signs):
                frequency = i ^ j
                for vertex in set((i, j)):
                    for index, a in enumerate(cut.groups[vertex]):
                        bit = sign ^ ((frequency & (index // 2)).bit_count() % 2)
                        word |= bit << (a - 1)
            assert cut.loss(word) == cut.baseline_loss and word not in modes
            modes.add(word)
            matching_counts[sum(i != j for i, j in pairs)] += 1
    assert matching_counts == {0: 16, 1: 48, 2: 12}
    diffuse = set()
    for function in range(1 << q):
        word = cut.baseline
        for group in cut.groups:
            for index, a in enumerate(group):
                word |= ((function >> (index // 2)) & 1) << (a - 1)
        assert cut.loss(word) == cut.baseline_loss
        if word not in modes:
            diffuse.add(word)
    assert len(diffuse) == 8
    graph = real_cut_graph(2, [], Q(1, 32))
    try:
        BipartiteClusterLaw(graph)
    except ValueError as error:
        assert "isolated" in str(error)
    else:
        raise AssertionError("an unpriced isolated cluster was accepted")
    return dict(matching_counts), len(diffuse)


def physical():
    rng = Random(882)
    g = ProjectiveLines(6)
    source = ExteriorProjectivePrint(ProjectiveLines(2), {3: 1}, 16)
    signs = source.point_stars[0] ^ g.syndrome(rng.getrandbits(g.points))
    results = []
    for joined in (False, True):
        rows = join_signed_blocks(g, signs, rng) if joined else g.raw_rows(signs)
        for decorated in (False, True):
            if joined and decorated:
                parsed = ProjectivePortSource(rows, decorated)
                generator = BipartiteNativeGenerator.joined(parsed)
                flat = BipartiteNativeGenerator.joined(parsed, 1)
                n = len(rows) * 25
                def score(word):
                    return direct_loss(canonical_rows(rows, decorated), word)
            else:
                printed, _ = scramble(rows, decorated, rng)
                generator = BipartiteNativeGenerator.from_printed(printed, joined=joined)
                flat = BipartiteNativeGenerator.from_printed(printed, 1, joined=joined)
                n = len(printed)
                def score(word):
                    return direct_loss(printed, word)
            optimum = 30 * (7 if joined else 1)
            cold = generator.sample_exact(rng)
            assert score(cold) == score(generator.minimum_word()) == optimum
            factors = generator.partition_factors(Q(1, 1000))
            assert factors[0][1] == 1 and 4 * g.order <= factors[0][0] <= 4 * g.order * Q(1001, 1000)
            assert factors[1] == (generator.ratio, 30)
            warm = flat.sample_exact(rng)
            assert set(warm) == set(cold) and flat.relative_partition(Q(1, 3)) == 1 << len(warm)
            flat_score = score(warm)
            assert abs(flat_score - Q(n, 8)) < n // 40
            results.append((n, len(cold), optimum, flat_score))
    return results, 3 * sum(r[0] for r in results)


if __name__ == "__main__":
    edge = real_cut_graph(2, [(0, 1)], Q(1, 4))
    print("all atoms, scripted acceptances, small support multiplicities, energy levels",
          all_weak_atoms(edge), all_weak_atoms(disconnected_graph()), flush=True)
    print("original nonswitchable path and corrected outer draws", actual_path(), flush=True)
    print("edgeless equal-weight modes by matching size, additional diffuse words", edgeless_minima(), flush=True)
    print("native rows, full sites, cold and uniform scores; microscopic evaluations", physical(), flush=True)
