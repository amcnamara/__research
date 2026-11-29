"""Connected sixty-slot triangles with a diffuse failing phase and passing thermal mass."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_phase_pairs_and_passive_records_on_one_signed_chain import code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from signed_thermal_fibers_of_disjoint_star_dependencies import RepeatedCircuitPhase
from synthesizing_pauli_clause_updates import binary_system, parity


def ring_of_triangles(cells, counts):
    if cells < 3 or len(counts) != 3 or any(r<2 or r%2 for r in counts):
        raise ValueError("three or more cells and even replication counts are required")
    p = cells*sum(counts)
    incoming = [[[] for _ in counts] for _ in range(cells)]
    outgoing = [[[] for _ in counts] for _ in range(cells)]
    site = p+1
    for c in range(cells):
        for first,second in product(range(3),repeat=2):
            for _ in range(5):
                for cell,kind in ((c,first),((c+1)%cells,second)):
                    outgoing[cell][kind].append(site)
                    incoming[cell][(kind+1)%3].append(site)
                site += 1
    rows = []
    pivot = 0
    for c in range(cells):
        for kind,r in enumerate(counts):
            for copy in range(r):
                pivot += 1
                flip = 1 if copy%2==0 else -1
                for j,(a,b) in enumerate(zip(outgoing[c][kind],incoming[c][kind],strict=True)):
                    rows.append((pivot if j<15 else -pivot,flip*a,-flip*b))
    return rows


def triple_integers():
    checks = 0
    for count in (2,4,10,20):
        for q in (F(1,4),F(3,4),F(65535,65536)):
            probability = [(1-q**r)/2 for r in (2,2,count)]
            for label in range(8):
                mass = F(1)
                opposite = F(1)
                for i,x in enumerate(probability):
                    a,b = (x,1-x) if label & (1<<i) else (1-x,x)
                    mass *= a
                    opposite *= b
                signed = (-1)**parity(label)*(mass-opposite)
                phase = (-1)**parity(label)*(1 if label.bit_count()<=1 else -1)
                assert signed and (signed>0) == (phase>0)
                checks += 1
    return checks


def physical(rng, counts):
    measured = []
    for decorated in (False,True):
        packets = print_native(ring_of_triangles(3,counts),decorated)[2]
        hidden,_ = transformed([row for packet in packets for row in packet],rng)
        rows,kind,mapping = recover_printed_junctions(hidden)
        model = SignedFourChecks(rows)
        code = code_for(model)
        reader = RepeatedCircuitPhase(code.rows)
        assert code.dimension == 6 and len(reader.groups) == 9
        assert sorted(len(g) for g in reader.groups) == sorted(3*list(counts))
        signs = Counter(v for star in model.slots.values() for v in star)
        assert all(signs[v] == signs[-v] for v in model.sites)
        assert len(model.sites) == 135
        if len(set(counts))==1:
            assert set(signs.values()) == {2*counts[0]}
        # A single rank-six dense syndrome table independently gives all 64 weights.
        types = reader.phase_on_types
        selected = [e for e in range(1 << 9)]
        space = {row_sum(types.rows,e) for e in selected}
        assert len(space) == 64
        spectrum = {}
        basis = list(types.basis.values())
        for z in range(64):
            restricted = [row for row,_ in basis]
            desired = [(row,(z>>j)&1) for j,row in enumerate(restricted)]
            character,_ = binary_system(desired,max(types.rows).bit_length())
            output = sum(1<<i for i,row in enumerate(code.rows) if parity(row&character))
            coefficient = sum(reader.phase(s)*(-1)**parity(s&character) for s in space)
            spectrum[output] = F(coefficient,64)**2
        assert len(spectrum) == 64 and sum(spectrum.values()) == 1
        assert sum(p*y.bit_count() for y,p in spectrum.items()) == F(len(code.rows),2)
        assert max(y.bit_count() for y in spectrum) == 3*(sum(counts)-min(counts))
        choice = reader.sample_word(rng)
        assert spectrum[choice]
        high,_ = binary_system([(row,(choice>>i)&1) for i,row in enumerate(code.binary)],code.variables)
        names = {v:i for i,v in enumerate(model.sites)}
        opposite = [((1<<names[abs(a)])^(1<<names[abs(b)]),1^(a<0)^(b<0))
                    for _,a,b in model.model.rows]
        fill,_ = binary_system(opposite,code.variables)
        cost,word = model.round_word({v:2*((high>>i)&1) for v,i in names.items()},
                                   fill={v:(fill>>i)&1 for v,i in names.items()})
        _physical_word(hidden,rows,kind,mapping,word,cost)
        assert cost == 0
        measured.append((len(hidden),len(code.rows),choice.bit_count(),cost))
    return measured


if __name__ == "__main__":
    rng = Random(854971)
    print("Exact unequal repetition likelihood signs",triple_integers(),flush=True)
    for counts in ((2,2,2),(2,2,10)):
        print("Literal connected degree-four-base prints and phase outputs",counts,physical(rng,counts),flush=True)
