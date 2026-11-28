"""A reversible global proposal to a witness read from the signed variable counts."""

from random import Random

from affine_physical_xor_path import weighted_stage_selector
from disjoint_xor_parity_blocks import DisjointParityStage
from physical_truth_density_barrier import less_frequent_literal
from three_binary_matchings_on_the_path import fixed_truth_blocks


def star_step(word, center, variables, stage_at, rng):
    """Return a truth word and its clamped stage. Variable IDs are positive integers."""
    count = len(variables)
    if word == center:
        fair = rng.getrandbits(count)
        other = sum(((fair >> i) & 1) << (v-1) for i, v in enumerate(variables))
    else:
        other = word
    center_stage = stage_at(center)
    if other == center:
        return center, center_stage
    leaf_stage = stage_at(other)
    select = weighted_stage_selector(((center_stage, 1), (leaf_stage, 1 << count)))
    selected = select(rng)
    return (center if selected is center_stage else other), selected


def prepare_truth_star(body, named_path, clauses, copies=24, target_word=None):
    """Build a full physical update. Supply the ordered parent pairs and signed source triples."""
    clauses = tuple(tuple(row) for row in clauses)
    ids = {name: i for i, name in enumerate(body.parent_ids)}
    path = tuple(tuple(ids[v] for v in edge) for edge in named_path)
    variables = sorted({abs(v) for row in clauses for v in row})
    variable_mask = sum(1 << (v-1) for v in variables)
    center = (less_frequent_literal((row, 1) for row in clauses)
              if target_word is None else target_word)
    if not isinstance(center, int) or center < 0 or center & ~variable_mask:
        raise ValueError("target contains a bit outside the old variables")

    def stage_at(word):
        return DisjointParityStage(body.stage, fixed_truth_blocks(path, clauses, word), copies)

    def draw(word, rng):
        if word < 0 or word & ~variable_mask:
            raise ValueError("word contains a bit outside the old variables")
        result, stage = star_step(word, center, variables, stage_at, rng)
        return result, body.named_draw(*stage.prepare_full_sampler()(rng))
    return draw


def check_microscopic():
    from fractions import Fraction as F
    from affine_physical_xor_path import local_interval
    from check_affine_physical_xor_path import literal_syndrome_masses, scattered
    from xor_output_parity_path import ParityStage

    body, flat, pieces = scattered(edge_count=2)
    masses = literal_syndrome_masses(body, flat, pieces)
    stages = [ParityStage(body.stage, {(0, 1): x & 1, (1, 2): x >> 1}, 2)
              for x in range(4)]
    center = 3
    for leaf in range(3):
        lo, hi = local_interval(stages[leaf], F(1, 16))
        lc, hc = local_interval(stages[center], F(1, 16))
        forward = F(masses[center], masses[center]+4*masses[leaf])
        assert lc/(lc+4*hi) <= forward <= hc/(hc+4*lo)
        assert masses[leaf]*forward == masses[center]*(1-forward)/4
    rng = Random(8617)
    draws = 0
    for initial in (0, 1, 2, 3, 3, 3):
        end, stage = star_step(initial, center, (1, 2), stages.__getitem__, rng)
        named, _ = body.named_draw(*stage.prepare_full_sampler()(rng))
        actual = sum((named[body.work_ids[2*j][0]] ^ named[body.work_ids[2*j+1][0]]) << j
                     for j in range(2))
        assert actual == end and (initial == center or end in (initial, center))
        draws += 1
    return len(masses), 3, draws


if __name__ == "__main__":
    print("Microscopic truth masses, balanced star edges and completed updates:", check_microscopic(), flush=True)
    from dataclasses import replace
    from check_affine_physical_xor_path import scattered
    from physical_xor_parent_law import ParentStage
    from three_binary_matchings_on_the_path import accepts, encode, matchings

    body, _, _ = scattered(edge_count=36, signed_edge=None)
    body = replace(body, stage=ParentStage(body.stage.base, body.stage.reads, body.stage.count))
    path = tuple(zip(body.parent_ids, body.parent_ids[1:]))
    clauses = [(-1, -2, 3)]
    result, (bits, colors) = prepare_truth_star(body, path, clauses, 2)(7, Random(557))
    parity_word = sum((bits[body.work_ids[2*j][0]] ^ bits[body.work_ids[2*j+1][0]]) << j
                      for j in range(36))
    assert all(accepts(layer, parity_word) for layer in matchings(clauses))
    assert (encode(clauses, result, [None]) ^ parity_word) % (1 << 12) == 0
    print("Completed 36-edge star update, named Boolean sites and physical colors:",
          result, len(bits), len(colors))
