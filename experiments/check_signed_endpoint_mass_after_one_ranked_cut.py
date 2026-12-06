"""Test the original weighted graph, including a degree-five pair with identical entropy data."""

from collections import Counter
from fractions import Fraction as F

from check_punctured_endpoint_counts_on_signed_sat_prints import two_domain_graph
from reading_a_projected_sat_hole_pair_after_rank_deletion import projected_hole_pair
from reading_folded_sat_unions_by_ranked_bank_degrees import ranked_bank_cut
from reading_old_sat_signs_from_folded_transition_entropies import infer_negative_count, signed_transition_entropy
from reading_signed_counts_from_punctured_sat_banks import endpoint_weights
from reading_signed_sat_occurrences_from_one_ranked_cut import balanced_endpoint_mass


def selected_laws(exposure, quantities):
    sites,pairs,flips,probes,matching = exposure
    laws = {}
    for j,pair in enumerate(pairs):
        arms = []
        for bit,edges in enumerate(pair):
            if j < 3:
                weights = Counter()
                for h,qty in zip((0,7),quantities,strict=True):
                    for edge,mass in matching[h][j][bit].items():
                        weights[edge] += qty*mass
                assert set(weights) <= set(edges)
            else:
                weights = Counter(edges)
            total = sum(weights.values())
            arms.append({e:F(m,total) for e,m in weights.items()})
        laws[tuple(pair)] = tuple(arms)
    return laws


def aligned_counts(read, pairs, flips):
    order = {}
    for j,pair in enumerate(pairs):
        key = tuple(pair)
        order[key] = (j,flips[j])
        order[key[::-1]] = (j,1 ^ flips[j])
    numbers = {}
    for row,count in read.counts.items():
        h = 0
        for literal in row:
            j,gauge = order[tuple(map(frozenset,read.banks[abs(literal)-1]))]
            assert j < 3
            h |= (int(literal < 0) ^ gauge)<<j
        numbers[h] = count
    return numbers


def compare():
    exposure = two_domain_graph(with_matching_probes=True)
    sites,pairs,flips,probes,_ = exposure
    cut = ranked_bank_cut(sites,pairs,1)
    assert cut.removed == {6,264}
    answers = []
    for quantities in ((2,1),(1,2),(3,2),(2,3)):
        total = sum(quantities)
        observed = Counter()
        for h,qty in zip((0,7),quantities,strict=True):
            for e,m in probes[h].items():
                observed[e] += F(qty*m,128*total)
        weights = endpoint_weights(observed)
        errors = []
        for z in range(8):
            bits = [z>>j & 1 for j in range(3)]+[1,1]
            edges = (e for pair,b,g in zip(pairs,bits,flips,strict=True) for e in pair[b^g])
            missing = 1-balanced_endpoint_mass(sites,edges,weights,cut.removed)
            wanted = dict(zip((0,7),quantities)).get(z,0)
            assert round(total*missing) == wanted
            errors.append(abs(missing-F(wanted,total)))
        if total == 5:
            laws = selected_laws(exposure,quantities)
            readings = [signed_transition_entropy(arm,keep_relative_sign=False)
                        for pair in pairs[:3] for arm in laws[tuple(pair)]]
            assert readings == [0]*6
            try:
                infer_negative_count(0,0,F(1,2**40),F(1,2**39))
            except ValueError:
                pass
            else:
                raise AssertionError("the zero-entropy selected laws passed a separated calibration")
            read = projected_hole_pair(laws)
            assert len(read.common) == 24 and len(read.union) == 32 and len(read.common[read.selected]) == 257
            assert aligned_counts(read,pairs,flips) == {0:quantities[0],7:quantities[1]}
            answers.append(read.selected)
        print("Hidden projected masses",quantities,"max missing-mass error",max(errors),
              "one ranked cut",sorted(cut.removed),flush=True)
    assert answers[0] != answers[1]
    print("All six incident arm entropies zero in each degree-five model; whole recovered counts",
          "(3,2) versus (2,3); distinct returned common evaluations",answers,flush=True)


if __name__ == '__main__':
    compare()
