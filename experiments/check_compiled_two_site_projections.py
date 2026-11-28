"""Verify conditional optimum preservation and decode damaged printed occurrence words."""

from collections import Counter
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from compiling_clauses_into_two_site_projections import compile_source, round_printed_word
from forest_after_bounded_elimination import ReducedForest
from joint_projection_clause_forest import ProjectedForest
from sampling_a_forest_after_literal_contraction import degree_four_presentation, lift_to_printed
from sampling_a_random_clause_forest import padded_image
from two_block_raw_spin_search import loss


def parameters(model, interface):
    hubs = [0]*model.reduced.sites
    for old, value in interface.items():
        label = model.reduced.mapping[old-1]
        hubs[abs(label)-1] = value ^ (label < 0)
    return hubs


def checks():
    rng = Random(401117)
    scopes = ((1, 5, 29), (5, 11, 29))
    first_packet = [tuple(v*s for v, s in zip(scopes[0], signs)) for signs in product((-1, 1), repeat=3)]
    cases = [[row] for row in first_packet] + [first_packet, first_packet[:-1], first_packet[:3]+[scopes[1]]]
    compared = perturbed = alternatives = 0
    for rows in cases:
        compiled = compile_source(rows)
        work = compiled.clauses
        degree = Counter(abs(v) for row in work for v in row)
        D = max(Counter(abs(v) for row in rows for v in row).values())
        B = max(11, 2*D+4)
        assert max(degree.values()) <= B
        chunks = degree_four_presentation(work)
        image = padded_image(chunks)
        assert len(image[0]) <= 452*len(rows)
        model = ProjectedForest(ReducedForest(max(abs(v) for row in chunks for v in row), chunks))
        assert not model.reduced.history and len(model.scopes) == 2*len(rows)
        assert sum(len(s) == 3 for s in model.scopes) == len(rows)
        assert all(len(body) <= 2 for body, _, _ in model.fillings)
        observed = []
        old_sites = tuple(range(1, len(compiled.old_names)+1))
        for old in product((0, 1), repeat=len(old_sites)):
            original = direct_loss(rows, dict(zip(compiled.old_names, old)))
            pins = compiled.optimal_interface(old)
            hubs = parameters(model, pins)
            restored = model.restore(hubs)
            printed = lift_to_printed(restored, image, rng)
            assert model.cost(hubs) == loss(printed, image[0]) == original
            assert round_printed_word(printed, image[3], work, chunks, old_sites) == old
            observed.append(original)
            compared += 1
            for _ in range(24):
                damaged = list(printed)
                for i in rng.sample(range(len(printed)), rng.randrange(1, 12)):
                    damaged[i] ^= 1
                decoded = round_printed_word(damaged, image[3], work, chunks, old_sites)
                assert direct_loss(rows, dict(zip(compiled.old_names, decoded))) <= 2*(B//2)*loss(damaged, image[0])
                perturbed += 1
            if len(rows) <= 4:
                sites = [v for pair in compiled.interfaces for v in pair]
                for values in product((0, 1), repeat=len(sites)):
                    alternative = parameters(model, pins | dict(zip(sites, values)))
                    assert model.cost(alternative) >= original
                    alternatives += 1
        assert min(observed) == int(len(rows) == 8)
    return compared, alternatives, perturbed


if __name__ == "__main__":
    assignments, alternatives, damaged = checks()
    print(f"{assignments} original words lifted at exact loss, {alternatives:,} alternate interfaces")
    print(f"{damaged:,} corrupted proper printed words decoded within the original loss bound")
