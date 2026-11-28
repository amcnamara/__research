"""Literal charge, phase partition, majority ownership, and omitted-join comparisons."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_walls_on_three_frustrated_triangle_laps import layout
from four_phase_native_triangle_laps import FourPhaseLaps, LABEL_RATE, PhaseGas, SUPPORT_RATE, VACANCY_WIDTH
from joint_parity_messages_for_clause_windows import BlockWindowLaw
from walls_on_three_frustrated_triangle_laps import class_laps, distinct_nearby, host_edges, joint_loss, private_weight


def exact_chart_sums():
    law = FourPhaseLaps(layout(4, 73))
    archive = {mode: Counter() for mode in ("open", "closed", "printed")}
    slots = range(law.length)
    counts = Counter()
    for b, h, p in law.enumerate_words():
        opened = law.exponents(b, h, "open")
        closed = law.exponents(b, h, "closed")
        printed = law.exponents(b, h, "printed")
        assert printed[0] == 2*joint_loss(b, h, law.length)-3*law.length
        assert opened[0] <= printed[0] <= opened[0]+6
        assert opened[1] <= printed[1] <= opened[1]+6
        for mode, exponents in (("open", opened), ("closed", closed), ("printed", printed)):
            archive[mode][p, exponents] += 1
        counts[p] += 1
    assert sum(counts.values()) == 32**law.n and counts[None] > 0
    totals = {}
    for mode, histogram in archive.items():
        sectors = Counter()
        for (p, exponents), count in histogram.items():
            sectors[p] += count*law.integer_weight(*exponents)
        totals[mode] = sectors
    for mode in ("printed", "closed"):
        score, scale = private_weight(law.order, closed_laps=mode == "closed")
        actual = sum(map(score, range(1 << law.length)))*scale
        assert F(sum(totals[mode].values()), law.integer_scale)*law.unit == actual
    assert F(sum(totals["printed"].values()), law.integer_scale)*law.unit == BlockWindowLaw(law.literal).full_mass()
    canonical = Counter()
    for b, h, p in law.enumerate_words(canonical=True):
        canonical[p] += law.integer_weight(*law.exponents(b, h, "open"))
    assert all(8*canonical[p] == total for p, total in totals["open"].items())
    assert F(canonical[None], law.integer_scale) <= F(1, 32**law.n)
    assert law.residual_at(0) is not None and law.residual_at(canonical[None]-1) is not None
    assert law.residual_at(canonical[None]) is None
    chart_checks = compare_gases(law, totals, canonical)

    rng = Random(743)
    literal_checks = 0
    for _ in range(192):
        labels = tuple(rng.randrange(32) for _ in range(law.n))
        b, h = law.packed(labels)
        word = law.complete(b, h, rng)
        assert set(word) == {abs(v) for row in law.literal.clauses for v in row}
        extra = sum(not (word[t.packet.left] or word[t.packet.right] or word[t.packet.helpers[0]])
                    for t in law.literal.transfers)
        zero = sum(not ((h >> i) & 1 or (h >> ((i+1) % law.length)) & 1) for i in slots)
        conditional = law.t**extra / ((1 << (law.length+1)) * 2**(law.length-zero)*(1+law.t)**zero)
        assert law.unit*law.weight(b, h, "printed")*conditional == law.t**direct_loss(law.literal.clauses, word)
        literal_checks += 1
    basis = lambda mode: [totals[mode][p].bit_length()-law.integer_scale.bit_length() for p in (0,1,2,3,None)]
    return sum(counts.values()), len(canonical), literal_checks, chart_checks, {m: basis(m) for m in totals}


def components_of(ports, sites):
    unseen = set(sites)
    components = []
    while unseen:
        comp = set()
        todo = {unseen.pop()}
        while todo:
            comp.update(todo)
            todo = unseen & set().union(*(ports[v] for v in todo))
            unseen -= todo
        components.append(frozenset(comp))
    return components


def compare_gases(law, totals, canonical):
    gas_total = 0
    checks = 0
    envelope = F(1, 32**law.n)
    for p in range(4):
        gas = PhaseGas(law, p)
        base = law.packed([8*p]*law.n)
        assert law.weight(*base, "open") == 1
        assert law.weight(*base, "printed") == (1 if p == 0 else law.t*(1+law.t)/2)
        table = {}
        for size in range(law.n+1):
            for sites in combinations(range(law.n), size):
                comps = components_of(law.ports, sites)
                table[frozenset(sites)] = prod(gas.component_mass(c) for c in comps)
                checks += len(comps)
        partition = sum(table.values())
        gas_total += partition
        for v in range(law.n):
            vacuum = sum(w for c, w in table.items() if v not in c)
            assert 1 <= partition/vacuum <= 1+VACANCY_WIDTH
        majority = sum(w for c, w in table.items() if 2*len(c) < law.n)
        assert majority*law.integer_scale == canonical[p]
        # Force a real birth and a forbidden (majority-cap) proposal.
        class FirstSlot:
            def randrange(self, stop):
                return 0
        root = frozenset({0})
        decoration = gas.draw_decoration(root, FirstSlot())
        assert set(decoration) == root and gas.decoration_weight([0], [decoration[0]]) <= LABEL_RATE
        assert gas.draw_decoration(gas.host, FirstSlot()) is None
    denominator = 8*law.integer_scale*(gas_total+envelope)
    accepted = sum(totals["printed"].values())/denominator
    assert F(1, 40) <= accepted <= 1
    return checks, accepted.numerator*10**8//accepted.denominator


def end_to_end():
    rng = Random(90371)
    counts = []
    for n, draws in ((4, 6), (12, 3), (24, 1)):
        order = layout(n, 217+n)
        if n == 24:
            shuffle = Random(12573)
            for _ in range(632):
                order = class_laps(n, shuffle)
            edges = host_edges(order)
            assert len(edges) == 3*n and distinct_nearby(order)
            assert nx.edge_connectivity(nx.Graph(list(edges))) == 6
        law = FourPhaseLaps(order)
        draw = law.prepare_sampler()
        for _ in range(draws):
            word = draw(rng)
            b = h = extra = 0
            for i, transfer in enumerate(law.literal.transfers):
                packet = transfer.packet
                u, v = packet.edge
                b |= (word[u] ^ word[v]) << i
                h |= word[packet.left] << i
                extra += not (word[packet.left] or word[packet.right] or word[packet.helpers[0]])
            assert direct_loss(law.literal.clauses, word) == joint_loss(b, h, law.length)+extra
        counts.append((len(law.literal.clauses), draws))
    return counts


def simplification_controls():
    order = layout(512, 9123)
    edges = host_edges(order)
    n = len(order)//3
    i = next(i for i, m in enumerate(order) if edges[tuple(sorted((m//3, order[i-1]//3)))] > 1)
    improving = 0
    for j in range((i//n)*n+i%2, (i//n+1)*n, 2):
        if min(abs(j-i), len(order)-abs(j-i)) <= 4:
            continue
        moved = list(order)
        moved[i], moved[j] = moved[j], moved[i]
        if distinct_nearby(moved) and len(host_edges(moved)) > len(edges):
            improving += 1
    assert 3*improving >= n
    return improving


def small_set_controls():
    results = []
    for n in (4, 8):
        law = FourPhaseLaps(layout(n, 861+n))
        minimum = [3*n]*(n//2+1)
        diffuse = 3*n
        for records in product(range(4), repeat=n):
            z = sum(law.full_labels[v][8*p][0] for v, p in enumerate(records))
            w = ((z ^ law.previous(z, False)) & ~law.starts).bit_count()
            for p in range(4):
                size = n-records.count(p)
                if 0 < size <= n//2:
                    minimum[size] = min(minimum[size], w)
                    assert 8*w >= size
            if 2*max(map(records.count, range(4))) <= n:
                diffuse = min(diffuse, w)
                assert 16*w >= n
        results.append((n, minimum[1:], diffuse))
    return results


if __name__ == "__main__":
    assert 7*SUPPORT_RATE < F(1, 8) and VACANCY_WIDTH < F(1, 1 << 65)
    print("Complete joint pairs, sectors, absolute microscopic atom checks and log2 phase floors", exact_chart_sums())
    print("Internal walls by number of changed names and least diffuse wall count", small_set_controls())
    print("Complete original-strength sampler draws by printed clause count", end_to_end())
    print("Improving same-parity donors at one repeated edge in 512 triangles", simplification_controls())
