"""A reversible global proposal to a witness read from the signed variable counts."""

from math import comb
from random import Random

from affine_physical_xor_path import weighted_stage_selector
from disjoint_xor_parity_blocks import DisjointParityStage
from physical_truth_density_barrier import less_frequent_literal
from three_binary_matchings_on_the_path import fixed_truth_blocks


def choose_endpoint(left, right, left_factor, right_factor, stage_at, rng):
    left_stage, right_stage = stage_at(left), stage_at(right)
    select = weighted_stage_selector(((left_stage, left_factor), (right_stage, right_factor)))
    selected = select(rng)
    return (left if selected is left_stage else right), selected


def star_step(word, center, variables, stage_at, rng, radius=None):
    """Return a truth word and its clamped stage. Variable IDs are positive integers."""
    count = len(variables)
    if word == center:
        fair = rng.getrandbits(count)
        other = sum(((fair >> i) & 1) << (v-1) for i, v in enumerate(variables))
    else:
        other = word
    if other == center or (radius is not None and (other ^ center).bit_count() > radius):
        return word, stage_at(word)
    return choose_endpoint(center, other, 1, 1 << count, stage_at, rng)


def shell_pair(word, center, variables, band, shell, radius, rng):
    """Propose an undirected pair and its two reverse-corrected weights, or a hold."""
    matching = [1 << (v-1) for v in variables if not ((word ^ center) >> (v-1) & 1)]
    n, i = len(variables), len(matching)
    if band[0] <= i <= band[1]:
        if not 0 < shell-i <= radius:
            return None
        left = word
        differing = [1 << (v-1) for v in variables if (word ^ center) >> (v-1) & 1]
        right = left ^ sum(rng.sample(differing, shell-i))
    elif i == shell:
        right = word
        flags = rng.getrandbits(shell)
        left = right ^ sum(bit for j, bit in enumerate(matching) if flags >> j & 1)
        i = shell-flags.bit_count()
        if not (band[0] <= i <= band[1] and 0 < shell-i <= radius):
            return None
    else:
        return None
    return left, right, 1 << shell, comb(n-i, shell-i)


def raise_density_step(word, center, variables, stage_at, rng):
    n = len(variables)
    band = ((999*n + 1999)//2000, 1001*n//2000)
    pair = shell_pair(word, center, variables, band, 1539*n//2000, 27*n//100, rng)
    if pair is None:
        return word, stage_at(word)
    return choose_endpoint(*pair, stage_at, rng)


def bounded_star_step(word, center, variables, stage_at, rng):
    return star_step(word, center, variables, stage_at, rng, radius=27*len(variables)//100)


def prepare_truth_star(body, named_path, clauses, copies=24, target_word=None, transition=star_step):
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
        result, stage = transition(word, center, variables, stage_at, rng)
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
