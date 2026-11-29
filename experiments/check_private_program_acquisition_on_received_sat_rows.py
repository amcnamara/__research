"""Verify fresh-program normalization on literal retained rows of both SAT printers."""

from fractions import Fraction as F
from itertools import product
from math import lcm
from random import Random

from check_full_sat_temperature_with_nonzero_block_couplings import native_restrictions
from check_normalized_sat_temperature_after_one_or_two_qubits import (
    expectation, program_vector, square_effects,
)
from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from contracting_private_sat_blocks_with_weak_terminal_couplings import (
    SignedBlockCurve, fill_named_high_bits,
)
from full_temperature_marginals_on_signed_diamonds import DiamondBulkLaw, LOCAL_BITS
from normalized_sat_rows_from_private_quantum_messages import MeasuredAffineRows
from transporting_one_pinned_sector_of_the_retained_sat_law import image


def program_outcomes(frame):
    """Measure an equal mixture of a pure Pauli translate and the maximally mixed state."""
    state = program_vector(1, frame)
    return tuple((expectation(state, e) + F(1,4))/2 for e in square_effects(1))


def exact_local_law(reference, block, weight):
    joint = reference.joint(block, weight)
    masses = [weight**v for v in block.losses]
    scales = [sum(masses[u::4]) for u in range(4)]
    result = [joint[u%4]*mass/scales[u%4] for u,mass in enumerate(masses)]
    assert sum(result) == 1
    return result


def physical_controls(decorated, rng):
    reports = []
    for printed, reader, sites, far, ids, records in native_restrictions(rng, decorated):
        reference = DiamondBulkLaw.from_masks(records)
        curve = SignedBlockCurve.from_masks(records)
        block = reference.blocks[0]
        indices = [next(i for i,(edge,_) in enumerate(curve.records) if edge == e)
                   for e in block.edges]
        masks = tuple(records[i][0] for i in indices[:2])
        observed = MeasuredAffineRows(records, sites, masks)
        assert min(mask.bit_count() for mask in masks) == 60
        assert max(observed.degrees) <= 128
        # Read three marks directly from the globally relabeled physical scopes.
        cols = {v:i for i,v in enumerate(reader.checks.sites)}
        slots = [reader.checks.slots[reader.checks.pivots[ids[i]]] for i in indices[:3]]
        marks = [records[i][1] for i in indices]
        atoms = attempts = draws = 0
        changed = [0] * len(indices)
        for weight in (F(1), F(7,8), F(1,256)):
            local = exact_local_law(reference, block, weight)
            chain = curve.chain(weight)
            for _ in range(2):
                frame = rng.getrandbits(sites)
                shift = image(masks, frame)
                hot = program_outcomes(shift)
                scale = lcm(*(p.denominator for p in hot))
                numerators = [int(p*scale) for p in hot]
                # Local bits describe the unshifted reference word. A translated
                # reference is X=Y+g. All its included errors are unchanged.
                values = [shift ^ (bits[0] + 2*bits[1]) for bits in LOCAL_BITS]
                acceptance = sum(mass*hot[v] for mass,v in zip(local,values))
                assert F(1,8) <= acceptance <= 1 and observed.acceptance_floor(weight) <= acceptance
                posterior = [mass*hot[v]/acceptance for mass,v in zip(local, values)]
                assert sum(posterior) == 1
                # Sum the four independent program/word event columns separately.
                for v in range(4):
                    joint = [m*hot[v] if value==v else 0 for m,value in zip(local,values)]
                    assert sum(joint)/acceptance == sum(p for p,value in zip(posterior,values) if value==v)
                    atoms += len(joint)
                for j,i in enumerate(indices):
                    before = reference.failed(i, weight)
                    after = sum(p for p,bits in zip(posterior,LOCAL_BITS) if bits[j] != marks[j])
                    assert before == sum(p for p,bits in zip(local,LOCAL_BITS) if bits[j] != marks[j])
                    changed[j] += before != after

                def gibbs_word(random):
                    parents, _ = chain.terminal_draw(random)
                    spins = chain.completed_spins(parents, random)
                    return fill_named_high_bits(records, sites, spins, random) ^ frame

                def measure(random):
                    return weighted_choice(numerators, random)

                for _ in range(3):
                    word, used = observed.draw(gibbs_word, measure, rng)
                    for i, site_list, sign in zip(indices[:3], slots, marks):
                        literal = sign ^ (sum(((word^frame)>>cols[abs(v)])&1 for v in site_list) % 2)
                        assert literal == (sign ^ ((records[i][0] & (word^frame)).bit_count()%2))
                    draws += 1
                    attempts += used
        assert min(changed[:2]) > 0
        reports.append((len(printed), len(records), far, atoms, draws, attempts, changed))
    return reports


def capped_controls():
    rng = Random(391)
    rows = MeasuredAffineRows(((3,0),(6,1)), 3, (3,6))
    assert rows.draw(lambda _: 0, lambda _: 3, rng, max_trials=2) is None
    for word, value in product(range(8), range(4)):
        result = rows.draw(lambda _: word, lambda _: value, rng, max_trials=1)
        assert result == ((word,1) if value==image(rows.masks,word) else None)
    return 33


if __name__ == "__main__":
    print("Deterministic collision and cap tests", capped_controls(), flush=True)
    for decorated in (False, True):
        print("Native rows, retained records, far signing, local joint atoms, draws, trials, changed marks",
              physical_controls(decorated, Random(6148+decorated)), flush=True)
