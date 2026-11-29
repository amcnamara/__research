"""Exact Fourier, signed collision, majority, and physical word checks."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_phase_pairs_and_passive_records_on_one_signed_chain import code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from signed_thermal_fibers_of_disjoint_star_dependencies import DisjointThermalPhase, majority_spectrum
from synthesizing_pauli_clause_updates import binary_system, parity


def tiny_identities(rng):
    cases = 0
    for p in range(1,9):
        rows = [rng.randrange(1,16) for _ in range(p)]
        syndromes = [row_sum(rows,e) for e in range(1 << p)]
        space = set(syndromes)
        words = {sum(parity(x&r) << i for i,r in enumerate(rows)) for x in range(16)}
        for rho in (F(1,4),F(1,8),F(1,2**17)):
            q = 1-2*rho
            for target in (0,(1 << p)-1,rng.getrandbits(p)):
                mass = {s:F(0) for s in space}
                signed = mass.copy()
                for e,s in enumerate(syndromes):
                    weight = rho**e.bit_count()*(1-rho)**(p-e.bit_count())
                    mass[s] += weight
                    signed[s] += (-1)**parity(e&target)*weight
                z = sum(q**(2*(word^target).bit_count()) for word in words)
                baseline = sum(q**(2*word.bit_count()) for word in words)
                collision = sum(v*v for v in mass.values())
                ratio = sum(v*v for v in signed.values())/collision
                assert ratio == z/baseline and collision == baseline/len(space)
                assert collision <= ((1-rho)**2+rho**2)**(len(space).bit_length()-1)
                dmin = min((word^target).bit_count() for word in words)
                assert q**(2*dmin) <= ratio <= min(1,len(space)*q**(2*dmin))
                for x in range(16):
                    coeff = sum(v*(-1)**parity(s&x) for s,v in signed.items())
                    word = sum(parity(x&r) << i for i,r in enumerate(rows))
                    assert coeff == q**((word^target).bit_count())
                cases += 1
    return cases


def spectrum_checks():
    checked = 0
    for n in (1,3,5,7,9,11):
        table = majority_spectrum(n)
        boundary = F(comb(n-1,n//2),1 << (n-1))
        assert table[1][1] == n*(boundary*(1 << n))**2
        assert sum(F(k*weight,1 << (2*n)) for k,(_,weight) in enumerate(table)) == n*boundary
        if n >= 5:
            assert boundary <= F(3,8)
        for k,(coefficient,_) in enumerate(table):
            marked = (1 << k)-1
            brute = sum((-1)**parity(marked&x)*(1 if 2*x.bit_count()<n else -1)
                        for x in range(1<<n))
            assert brute == coefficient
            checked += 1
    assert [mass for _,mass in majority_spectrum(3)] == [0,48,0,16]
    # Arbitrary intersecting fundamental circuits are excluded by the implementation.
    try:
        DisjointThermalPhase([1,1,1])
    except ValueError:
        pass
    else:
        raise AssertionError("the overlapping-circuit control was accepted")
    return checked


def circuit_rows(lengths):
    p = sum(lengths)
    rows = []
    next_site = p+1
    last_connector = None
    first_pivot = 1
    for n in lengths:
        if n < 3:
            raise ValueError("each circuit control has at least three pivots")
        names = [[next_site+30*v+j for j in range(30)] for v in range(n)]
        next_site += 30*n
        if last_connector is not None:
            names[0][0] = last_connector
        last_connector = names[-1][1]
        for v in range(n):
            for j in range(30):
                pivot = first_pivot+v
                rows.append((pivot if j<15 else -pivot,names[v][j],-names[v-1][j]))
        first_pivot += n
    return rows


def physical(rng):
    results = []
    for lengths in ((3,3,3,3),(3,5,7),(61,)):
        for decorated in (False,True):
            packets = print_native(circuit_rows(lengths),decorated)[2]
            hidden,_ = transformed([row for packet in packets for row in packet],rng)
            source,kind,mapping = recover_printed_junctions(hidden)
            model = SignedFourChecks(source)
            code = code_for(model)
            signs = DisjointThermalPhase(code.rows)
            assert sorted(d.bit_count() for d in signs.odd) == sorted(lengths)
            n = len(code.rows)
            for _ in range(12):
                e = rng.getrandbits(n)
                s = row_sum(code.rows,e)
                # Check the signed fiber with integer weights proportional to a 1:7 law.
                total = 0
                for chosen in product((0,1),repeat=len(signs.dependencies)):
                    label = e
                    for take,circuit in zip(chosen,signs.dependencies):
                        if take:
                            label ^= circuit
                    total += (-1)**parity(label)*7**(n-label.bit_count())
                assert signs.phase(s) == (1 if total>0 else -1) and total
            output = signs.sample_word(rng)
            high,_ = binary_system([(r,(output>>i)&1) for i,r in enumerate(code.binary)],code.variables)
            assert high is not None
            names = {v:i for i,v in enumerate(model.sites)}
            constraints = [((1<<names[abs(a)])^(1<<names[abs(b)]),1^(a<0)^(b<0))
                           for _,a,b in model.model.rows]
            fill,_ = binary_system(constraints,code.variables)
            colors = {v:2*((high>>i)&1) for v,i in names.items()}
            profile = model.profile(colors)
            assert [profile[p]//2 for p in model.pivots] == [(output>>i)&1 for i in range(n)]
            cost,word = model.round_word(colors,fill={v:(fill>>i)&1 for v,i in names.items()})
            _physical_word(hidden,source,kind,mapping,word,cost)
            assert cost == 0
            results.append((lengths,len(hidden),output.bit_count(),cost))
    return results


if __name__ == "__main__":
    rng = Random(408137)
    print("Exact signed Fourier and conditioned return comparisons",tiny_identities(rng),flush=True)
    print("Complete majority weight layers and influences",spectrum_checks(),flush=True)
    print("Hidden connected prints, sampled agreement and physical loss",physical(rng),flush=True)
