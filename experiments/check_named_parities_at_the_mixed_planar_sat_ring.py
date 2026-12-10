"""Check the measured whole bundles, independent names and the original ordered error trellis."""

from fractions import Fraction

import networkx as nx
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins, trellis_order
from check_joined_planar_sat_boundary_multiplicities import joined_diamonds, partial_field
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber, MeasuredErrorTrellis
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from synthesizing_pauli_clause_updates import parity
from random_column_bases_on_affine_sat import columns_of
from trellis_for_affine_path_evidence import profile


def evidence_for(case):
    """Only the fixture writer sees the old numbering. The reader receives physical names and bits."""
    signed = [case.native.mapping[v] for v in case.native.sites]
    masks = case.masks[:2]
    positions = [[i for i in range(mask.bit_length()) if (mask >> i) & 1] for mask in masks]
    names = [[abs(signed[i]) for i in part] for part in positions]
    offset = case.offsets[0] ^ case.offsets[1]
    for part in positions:
        for i in part:
            offset ^= 1 ^ int(signed[i] < 0)
    return ((tuple(names[0] + names[1]), 1 ^ offset), ((names[0][0],), 0), ((names[1][0],), 1))


def check_word(case, receiver, physical, evidence, named):
    loss, word = receiver.native.complete(named)
    assert case.from_physical(word) == named
    assert all(word[v] == target for v, target in physical.items())
    assert all(sum(word[v] for v in names) % 2 == target for names, target in evidence)
    assert literal_loss(case.native.printed, word, set(word)) == loss
    return loss


def narrow_trellis_order(ref, baseline):
    """Finish an incident edge interior next to one of its old endpoints in the received graph."""
    law = ref.spins
    columns = columns_of(baseline.equations, baseline.m)
    best_width, best_order = baseline.width, baseline.order
    for order in (list(nx.dfs_preorder_nodes(ref.old)), list(nx.bfs_tree(ref.old, 0)), list(range(law.n))):
        for reverse in (False, True):
            sequence = list(reversed(order)) if reverse else order
            seen, sites = set(), []
            for v in sequence:
                for j, (a, b) in enumerate(law.ends):
                    if (a == v and b in seen) or (b == v and a in seen):
                        path = (2,3,4,5,6,0,7,8,9,10,11,1)
                        if a == v:
                            path = (7,8,9,10,11,1,2,3,4,5,6,0)
                        sites.extend(law.n + 12*j + t for t in path)
                sites.append(v)
                seen.add(v)
            rank = {law.nodes[v]: i for i, v in enumerate(sites)}
            def key(i):
                group, h = ref.signed_scopes[i]
                free = tuple(sorted(rank[v] for v in group if v in rank))
                return (free[0] if free else -1, free, h)
            candidate = sorted(range(ref.rows), key=key)
            width = max(profile(columns, candidate)[0])
            if width < best_width:
                best_width, best_order = width, candidate
    return best_width, best_order


def test_ring(decorated):
    graph = joined_diamonds(3)
    rich, _ = triangle_rich_cubic(graph)
    case = independent_set_print(rich, decorated, repeats=1, seed=753900 + decorated)
    field = partial_field(graph, set(range(4)), seam=37)
    physical = physical_pins(case, case.frame(field, Random(51273)))
    whole, a, b = evidence_for(case)
    receiver = NumberedCyclicSAT(case.native.printed)
    ref = receiver.condition(receiver.read_pins(physical), weight=Fraction(1, 2))
    pin = min(physical)
    evidence = (whole, a, b, whole, ((pin,), physical[pin]), (a[0] + a[0], 0))
    fiber = NamedParityFiber(receiver.native, ref, evidence)
    alone = NamedParityFiber(receiver.native, ref, (a,b))
    assert len(fiber.logical) == 1 and len(fiber.lanes) == 2
    assert len(alone.logical) == 0 and alone.lift_count == fiber.lift_count == 1 << (29*len(ref.nodes)-2)
    left = (whole[0][::2], 1)
    right = (whole[0][1::2], whole[1] ^ 1)
    inferred = NamedParityFiber(receiver.native, ref, (left,right))
    assert len(inferred.lanes) == 1 and inferred.logical == fiber.logical
    assert not NamedParityFiber(receiver.native, ref, (left,)).logical
    assert not NamedParityFiber(receiver.native, ref, (right,)).logical
    partial_word = inferred.lift(inferred.uniform_logical(Random(385)), Random(673))
    assert all(parity(mask & partial_word) == bit for mask,bit in inferred.checks)
    for invalid in ((whole, (whole[0], 1 ^ whole[1])), (((pin,), 1 ^ physical[pin]),), (((), 1),)):
        try:
            NamedParityFiber(receiver.native, ref, invalid)
        except ValueError as exc:
            assert "contradict" in str(exc)
        else:
            raise AssertionError("empty evidence was admitted")
    for j in range(12):
        rng = Random(753902 + j)
        logical = fiber.uniform_logical(rng)
        named = fiber.lift(logical, rng)
        assert all(parity(mask & named) == value for mask, value in fiber.checks)
        assert parity(3 & case.logical(named)) == 1
    baseline = MeasuredErrorTrellis(receiver.fibers.records, fiber, trellis_order(ref))
    print("numbered sector, decorated, pivots, raw target, named and logical ranks, trellis width",
          decorated, ref.rows, whole[1], len(fiber.lanes), len(fiber.logical), baseline.width, flush=True)
    width, order = narrow_trellis_order(ref, baseline)
    baseline = MeasuredErrorTrellis(receiver.fibers.records, fiber, order)
    assert baseline.width == width
    baseline.prepare(15)
    named = baseline.draw(Random(79851))
    cost = check_word(case, receiver, physical, evidence, named)
    print("ordered trellis width, complete physical cost", width, cost, flush=True)
    return case, receiver, ref, physical, evidence, fiber, baseline


if __name__ == "__main__":
    for layout in (False, True):
        test_ring(layout)
