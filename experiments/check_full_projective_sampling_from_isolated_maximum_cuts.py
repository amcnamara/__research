"""Check isolated-cut detection, both rejection laws, planar unranking and the original clauses."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random

import networkx as nx

from check_full_projective_gibbs_sampling_at_bounded_cut_frustration import BOWTIE, physical, printed_pair_fixture
from check_sampling_signed_projective_line_quartets import Choices
from collinear_ports_in_projective_quartet_assemblies import MarkedLineTransfer
from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from estimating_full_projective_means_from_the_weak_pair_table import energy_census
from full_projective_sampling_from_isolated_maximum_cuts import (
    EvenCliqueOptima, IsolatedCutLaw, IsolatedNativeGenerator, UniformOptimalCutSource, optimal_cut_from_full_draw,
    transfer_relative_count,
)
from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from planar_optimal_cuts_for_projective_sampling import PlanarOptimalCuts
from programming_cuts_with_projective_point_pins import PinnedCut, sidon_names
from recovering_the_cut_graph_from_unpinned_projective_signs import NativeRecoveredCut, RecoveredCutGraph
from winding_at_signed_five_row_junctions import floor_log2


K4 = list(combinations(range(4), 2))


def uncut(edges, bits):
    return sum(bits[i] == bits[j] for i, j in edges)


def old_oracles():
    graphs = words_checked = total_ties = 0
    for graph in nx.graph_atlas_g():
        q = len(graph)
        if not 2 <= q <= 5 or not nx.is_connected(graph) or not nx.check_planarity(graph)[0]:
            continue
        law = PlanarOptimalCuts(q, graph.edges)
        costs = {bits: uncut(graph.edges, bits) for bits in product((0, 1), repeat=q)}
        optimum = min(costs.values())
        good = {bits for bits in costs if costs[bits] == optimum}
        ties = {i for bits in good for i in range(q) if (bits[:i] + (1 ^ bits[i],) + bits[i+1:]) in good}
        assert law.uncut == optimum and law.count == len(good)
        assert {law.unrank(r) for r in range(law.count)} == good
        assert set(law.tied_vertices()) == ties
        graphs += 1
        words_checked += len(costs)
        total_ties += len(ties)
    return graphs, words_checked, total_ties


def subcube_test():
    words = tuple(product((0, 1), repeat=4))
    trials = 0
    for base in words:
        for probabilities in product((Q(0), Q(1, 4), Q(1, 2)), repeat=4):
            weights = [prod(p if a != b else 1 - p for a, b, p in zip(base, bits, probabilities))
                       for bits in words]
            miss = sum(w for x, w in zip(words, weights) if uncut(K4, x) > 2)
            expected = sum(w * (uncut(K4, x) - 2) for x, w in zip(words, weights))
            passive = prod(1 - 2 * p for p in probabilities)
            assert miss >= (1 + (1 if uncut(K4, base) > 2 else -1) * passive) / 2
            assert expected >= sum(probabilities) / 3
            trials += 1
    bits = (0, 0, 1, 0, 1)
    changed = (0, 1, 1, 0, 1)
    assert uncut(BOWTIE, bits) == uncut(BOWTIE, changed) == 2
    # A fair bit on vertex 1 gives zero excess on the tied pair.
    original = PlanarOptimalCuts(5, BOWTIE)
    assert 1 in original.tied_vertices()
    return trials, original.tied_vertices()


def matching_restrictions():
    graphs = [g for g in nx.graph_atlas_g() if 2 <= len(g) <= 6 and nx.is_connected(g)
              and all(d % 2 for _, d in g.degree())] + [nx.complete_graph(8)]
    cases = 0
    for graph in graphs:
        q = len(graph)
        edges = list(graph.edges)
        losses = [sum(((bits >> i) ^ (bits >> j)) & 1 == 0 for i, j in edges) for bits in range(1 << q)]
        for active in range(1 << q):
            members = [i for i in range(q) if active >> i & 1]
            outside = sorted(set(range(q)) - set(members))
            used = set()
            for i, j in edges:
                if i in members and j in members and i not in used and j not in used:
                    used.update((i, j))
            certificate = max(len(used) // 2, len(members) - len(used))
            active_masks = [sum(bit << i for i, bit in zip(members, values))
                            for values in product((0, 1), repeat=len(members))]
            for exterior in product((0, 1), repeat=len(outside)):
                fixed = sum(bit << i for i, bit in zip(outside, exterior))
                costs = [losses[fixed | mask] for mask in active_masks]
                excess = sum(costs) - len(costs) * min(costs)
                assert 2 * excess >= len(costs) * certificate
                assert 3 * certificate >= len(members)
                cases += 1
    return len(graphs), cases


class AtomChoices(Choices):
    def getrandbits(self, width):
        return self.randrange(1 << width)


def weak_atoms(length, dimension, ratio, method):
    geometry, signs = printed_pair_fixture(4, K4, length, dimension, 18)
    graph = RecoveredCutGraph(geometry, signs, ratio)
    law = IsolatedCutLaw(graph, method=method)
    ranks = {law.optimum.unrank(i): i for i in range(law.ground_count)}
    words = tuple(ranks)
    sampler = UniformOptimalCutSource(graph, words[0], lambda rng: words[rng.randrange(len(words))])
    sampling_only = IsolatedCutLaw(graph, method=method, optimum=sampler)
    hist, _, minimum = energy_census(graph.model, graph.model.weak, graph.model.center)
    assert minimum == law.minimum and hist[minimum] == law.ground_count == 6
    rng = Random(6148)
    checked = near = far = 0
    masks = range(1 << law.k) if law.k <= 8 else [rng.getrandbits(law.k) for _ in range(700)]
    for local in masks:
        bits, edits, opt = law.owner(local)
        size = edits.bit_count()
        excess = law.table.loss(local) - minimum
        env = law.envelope(size, opt)
        assert ratio**excess <= env
        is_near = law.near(size, opt)
        v = Q(1, law.copy_den)
        common = (law.ground_count + law.far_mass) * (1 + v)**law.k
        if not is_near and method == "subcubes":
            proposed = law.far_mass / (1 << law.k) / (1 + v)**law.k
        else:
            category_per_word = 1 if is_near else law.far_mass / (1 << law.q)
            proposed = category_per_word * v**size / (1 + v)**law.k
        weighted = proposed * ratio**excess / (env * (law.ground_count + law.far_mass))
        assert weighted * common == ratio**excess
        if is_near:
            near += 1
        else:
            far += 1
        threshold = law.optimum.count * law.far_mass.denominator
        choices = [0 if is_near else threshold]
        if not is_near and method == "subcubes":
            choices.extend([1] * law.k + [local])
        else:
            choices.append(ranks[bits] if is_near else sum(a << i for i, a in enumerate(bits)))
            choices.extend(1 - ((edits >> j) & 1) for j in range(law.k))
        assert law.trial(AtomChoices(choices)) == law.table.port_word(local) ^ law.model.center
        if not is_near:
            choices = [sampling_only.far_mass.denominator, 0, 0, *choices[1:]]
            assert sampling_only.trial(AtomChoices([sampling_only.far_mass.denominator, 0, 1])) is None
        assert sampling_only.trial(AtomChoices(choices)) == law.table.port_word(local) ^ law.model.center
        checked += 1
    total = sum(n * ratio**(v - minimum) for v, n in hist.items())
    for eps in (Q(1, 32), Q(1, 1 << 20), Q(1, 1 << 96)):
        value = law.relative_sum(eps)
        assert value <= total <= (1 + eps) * value
    if length == 4:
        for eps in (Q(1, 10), Q(1, 1 << 30)):
            outer = 1 + graph.model.outside_tail
            assert outer <= 1 + eps / 16
            forward = transfer_relative_count(graph, law.optimum.uncut, eps, lambda tol: len(words),
                                              to_native=True, method=method)
            backward = transfer_relative_count(graph, law.optimum.uncut, eps, lambda tol: total * outer,
                                               to_native=False, method=method)
            assert forward / (1 + eps) <= total and total * outer <= forward * (1 + eps)
            assert len(words) / (1 + eps) <= backward <= len(words) * (1 + eps)
    return sum(hist.values()), checked, near, far, minimum


def triangle_chain(cells):
    edges = [(3*i + a, 3*i + b) for i in range(cells) for a, b in combinations(range(3), 2)]
    edges += [(3*i + 1, 3*(i + 1)) for i in range(cells - 1)]
    q = 3 * cells
    for v in range(3 * cells):
        if sum(v in edge for edge in edges) == 2:
            edges.append((v, q))
            q += 1
    return q, edges


def even_degree_control():
    diamond = K4[:-1]
    geometry, signs = printed_pair_fixture(4, diamond, 2, 8, 18)
    graph = RecoveredCutGraph(geometry, signs, Q(1, 16))
    law = IsolatedCutLaw(graph)
    assert law.method == "subcubes" and law.optimum.uncut == 1 and law.ground_count == 2
    hist, _, minimum = energy_census(graph.model, graph.model.weak, graph.model.center)
    assert hist[minimum] == 2 and minimum == law.minimum
    geometry, signs = printed_pair_fixture(3, list(combinations(range(3), 2)), 2, 7, 18)
    tied = RecoveredCutGraph(geometry, signs, Q(1, 16))
    try:
        IsolatedCutLaw(tied)
    except ValueError as exc:
        assert "differ at one vertex" in str(exc)
    else:
        raise AssertionError("accepted an even-degree triangle with flippable optimal spins")
    return sum(hist.values()), minimum, law.ground_count


def even_cliques():
    rng = Random(4660)
    rows = []
    for q in (6, 8, 10, 20, 50, 130):
        old = EvenCliqueOptima(q)
        bits = old.unrank(rng.randrange(old.count))
        assert sum(bits) == q // 2 and old.count == comb(q, q // 2)
        check = None
        if q <= 10:
            edges = list(combinations(range(q), 2))
            assert uncut(edges, bits) == old.uncut == q * (q - 2) // 4
            base = original_coherent_loss((0,) * q, edges)
            check = original_coherent_loss(bits, edges)[1]
            assert check == base[1] - (q // 2 * base[3])**2
        rows.append((q, old.uncut, old.count, check))
    geometry, signs = printed_pair_fixture(6, list(combinations(range(6), 2)), 2, 8, 29)
    graph = RecoveredCutGraph(geometry, signs, Q(3, 4))
    law = IsolatedCutLaw(graph)
    assert law.method == "matching" and isinstance(law.optimum, EvenCliqueOptima)
    hist, _, minimum = energy_census(graph.model, graph.model.weak, graph.model.center)
    assert hist[minimum] == law.ground_count == 20
    total = sum(n * Q(3, 4)**(e - minimum) for e, n in hist.items())
    assert law.relative_sum(Q(1, 100)) == total
    draws = [law.sample(rng) for _ in range(8)]
    assert all(graph.model.loss(graph.model.center ^ mask) in hist for mask in draws)
    return rows, (sum(hist.values()), len(set(draws)))


def original_coherent_loss(bits, edges):
    """Evaluate the original core syndrome by its cubic Walsh sum and add the mixed lines."""
    q = len(bits)
    names = sidon_names(q)
    length = 2 << (q - 1).bit_length()
    half = (1 << max(names).bit_length()) * length
    pairs = {names[i] ^ names[j]: (i, j) for i, j in combinations(range(q), 2)}
    labels = {name: i for i, name in enumerate(names)}
    edges = {tuple(sorted(e)) for e in edges}
    values = [1] * (2 * half)
    for d in range(1, half):
        pair = pairs.get(d // length)
        bit = int(pair in edges)
        if pair is not None and pair not in edges:
            bit = ((pair[0] ^ pair[1]) & ((d % length) // 2)).bit_count() % 2
        values[d] = 1 - 2 * bit
    for d in range(half):
        i = labels.get(d // length)
        values[half + d] = 1 - 2 * (bits[i] if i is not None else d % 2)
    size = len(values)
    core, remainder = divmod(size**3 - sum(c**3 for c in walsh(values)), 12 * size)
    assert remainder == 0
    mixed = q * length * (31 * size) // 4
    return core, core + mixed, size, length


def growing():
    rng = Random(495)
    rows = []
    for cells in (1, 2, 3, 7, 17, 32):
        q, edges = triangle_chain(cells)
        law = PlanarOptimalCuts(q, edges)
        assert law.uncut == cells and law.count == 2 * 3**cells and not law.tied_vertices()
        words = [law.unrank(v) for v in (0, law.count - 1, rng.randrange(law.count))]
        assert all(uncut(edges, bits) == cells for bits in words)
        native = None
        if cells <= 3:
            base = original_coherent_loss((0,) * q, edges)
            calculated = {original_coherent_loss(bits, edges) for bits in words}
            assert len(calculated) == 1
            core, native, order, length = calculated.pop()
            assert native == base[1] - length**2 * (len(edges) - cells)
            if cells == 1:
                literal = PinnedCut(q, edges)
                assert all(literal.loss(literal.coherent(bits)) == core for bits in words)
        rows.append((cells, q, law.count, native))
    return rows


def activities():
    floors = []
    for decorated in (False, True):
        good, bad, _, _ = parity_polynomials(decorated).evaluate(COLD)
        inner = MarkedLineTransfer(4, decorated, COLD)
        floors.append((floor_log2(good / bad), floor_log2(1 / inner.ratio)))
    assert floors == [(252, 1763), (252, 1767)]
    return floors


def reverse(geometry, signs):
    rows = geometry.raw_rows(signs)
    decoded = NativeRecoveredCut.single(rows)
    source = IsolatedNativeGenerator.single(rows)
    bad = decoded.lift((0, 0, 0, 0))
    graph = decoded.graph
    assert graph.model.loss(decoded.read_ports(bad)) > source.weak.minimum
    rng = Random(8146)
    words = []
    for _ in range(4):
        proposals = iter((bad, source.sample_exact(rng)))
        recovered = optimal_cut_from_full_draw(decoded, lambda: next(proposals), 2)
        assert next(proposals, None) is None and graph.cut_size(recovered) == 4
        words.append(recovered)
    return len(words), len(set(words))


if __name__ == "__main__":
    print("planar graphs, exhaustive old words, tied vertices", old_oracles(), flush=True)
    print("strict subcube fields and the tied bowtie boundary", subcube_test(), flush=True)
    print("odd graphs and exact fair restrictions with boundary signs", matching_restrictions(), flush=True)
    for length, dimension, ratio in ((2, 8, Q(1, 16)), (4, 9, Q(1, 1 << 32))):
        for method in ("subcubes", "matching"):
            print("independent census, scripted atoms, near/far descriptions, minimum", length, method,
                  weak_atoms(length, dimension, ratio, method), flush=True)
    print("growing cut minima, exact counts and original zero-pin scores", growing(), flush=True)
    print("strict even-degree diamond and rejected tied triangle", even_degree_control(), flush=True)
    print("nonplanar even cliques, optimum counts, native port scores, warm weak law", even_cliques(), flush=True)
    print("binary logarithm floors of inverse odds on bare and decorated line laws", activities(), flush=True)
    geometry, signs = printed_pair_fixture(4, K4, 1, 7, 18)
    print("whole native reverse draws after a known hot proposal", reverse(geometry, signs), flush=True)
    print("full native rows, words, scores and ground coefficients", physical(
        geometry, signs, generator=IsolatedNativeGenerator, options={}), flush=True)
