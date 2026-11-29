"""Finite tests of bounded-radius interference and arbitrary syndrome representatives."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random

from check_even_output_directions_and_modal_signed_subsystems import mixed_chain
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from grouped_tree_selection import rank
from identifying_the_binary_even_outputs_of_signed_mod_four_stars import EvenOutputCode
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def transpose(rows, label):
    out = 0
    while label:
        bit = label & -label
        out ^= rows[bit.bit_length()-1]
        label ^= bit
    return out


def layer_moments(rows,l,rng):
    p = len(rows)
    n = max(rows).bit_length()
    images = [transpose(rows,e) for e in range(1<<p)]
    distance = min(e.bit_count() for e in range(1,1<<p) if images[e]==0)
    assert distance>=2*l+1
    signs = [rng.choice((-1,1)) for _ in rows]
    labels = {e:rng.randrange(-5,6) for e in range(1<<p) if e.bit_count()<=l}
    mass = sum(v*v for v in labels.values())
    energies = [sum(s*(-1)**parity(r&x) for s,r in zip(signs,rows)) for x in range(1<<n)]
    amplitudes = [sum(v*(-1)**parity(images[e]&x) for e,v in labels.items()) for x in range(1<<n)]
    max_list = 0
    for k in range(4):
        radius = l+k
        multiplicities = Counter(images[e] for e in range(1<<p) if e.bit_count()<=radius)
        largest = max(multiplicities.values())
        max_list = max(max_list,largest)
        merged = defaultdict(int)
        for e,v in labels.items():
            merged[images[e]] += v
        moment = F(sum(a*a*s**(2*k) for a,s in zip(amplitudes,energies)),1<<n)
        assert moment == sum(v*v for v in merged.values()) <= largest*sum(v*v for v in labels.values())
        assert sum(v*v for v in labels.values()) <= (4*p*radius)**k*mass
        if 2*radius <= p and distance*p > 2*radius*(p-radius):
            assert largest*(distance*p-2*radius*(p-radius)) <= distance*p
        updated = defaultdict(int)
        for e,v in labels.items():
            for i,s in enumerate(signs):
                updated[e^(1<<i)] += s*v
        labels = updated
    return distance,max_list


def radius_constants():
    D = 3571320
    tiny = F(1,10**15)
    # h(a) <= a log(e/a) and log(10)<2.31.
    entropy = tiny*(1+15*F(231,100))
    read_rate = F(1,500000*D)
    assert 2*entropy < read_rate
    ratio = F(9,10**7)
    assert 19*ratio > F(60,D) and 2*ratio < F(1,2**19)
    assert 10**6*(ratio+ratio**2/2) < F(91,100)
    checks = 0
    for p in range(5,281):
        for radius in range(1,(p-1)//2+1):
            k = radius**2//(2*p)
            outer = radius+k
            if 2*outer > p:
                continue
            assert (2*radius+1)*p-2*outer*(p-outer) >= p+radius**2
            checks += 1
    return checks,read_rate,entropy


def programmed_transversals():
    # An odd dependency makes the target on these five rows inconsistent.
    rows = [1,2,4,8,15,16,32]
    n = 6
    base = {}
    for e in range(1<<len(rows)):
        base.setdefault(transpose(rows,e),e)
    odd = next(e for e in range(1,1<<len(rows)) if transpose(rows,e)==0 and parity(e))
    results = []
    for bent in (False,True):
        amplitudes = {}
        center = 39
        for s,e in base.items():
            phase = parity(center&s)
            if bent:
                phase ^= int(s&3==3) ^ int(s&12==12)
            encoded = e if parity(e)==phase else e^odd
            assert transpose(rows,encoded)==s and parity(encoded)==phase
            amplitudes[s] = (-1)**parity(encoded)
        distribution = {x:F(sum(v*(-1)**parity(s&x) for s,v in amplitudes.items())**2,4**n)
                        for x in range(1<<n)}
        support = [x for x,m in distribution.items() if m]
        expected = {center^d for d in range(16 if bent else 1)}
        assert set(support)==expected and {distribution[x] for x in support}=={F(1,len(expected))}
        results.append((len(support),max(distribution.values())))
    return results


def basis_extension(rng):
    tested = 0
    for n in range(1,6):
        for _ in range(8):
            rows = [[rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(4)]
                    for _ in range(rng.randrange(1,8))]
            code = EvenOutputCode(rows,n)
            profiles = set()
            for word in range(1 << (n+len(code.kernel))):
                colors = code.colors(word)
                before = tuple(code.sums(colors))
                if before in profiles:
                    continue
                profiles.add(before)
                basis,improved = code.extend_target_basis(colors)
                after = code.sums(improved)
                assert all(old!=2 or new==2 for old,new in zip(before,after))
                assert len(basis)==code.dimension and all(after[i]==2 for i in basis)
                tested += 1
    return tested


def diffuse_native_control(cells,decorated=None):
    source,_ = mixed_chain(cells)
    if decorated is not None:
        packets = print_native(source,decorated)[2]
        printed,_ = transformed([r for packet in packets for r in packet],Random(72523+decorated))
        del packets
        source,kind,mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    sites = checks.sites
    address = {v:i+1 for i,v in enumerate(sites)}
    slots = [[(1 if v>0 else -1)*address[abs(v)] for v in checks.slots[p]] for p in checks.pivots]
    code = EvenOutputCode(slots,len(sites))
    values,agreement = code.modal_subsystem()
    basis,values = code.extend_target_basis(values)
    assert len(basis)==code.dimension and code.sums(values).count(2)==agreement
    occupied = set()
    for v in range(len(sites)):
        if values[v]%2==0:
            occupied.add(v)
    # Choose independent columns among the even sites; they do not change the rounded word.
    chosen = []
    directions = []
    for i in sorted(occupied):
        direction = sum(((row>>i)&1)<<p for p,row in enumerate(code.binary))
        if rank(directions+[direction])>len(directions):
            chosen.append(i)
            directions.append(direction)
            if len(chosen)==2*cells:
                break
    assert len(chosen)==2*cells
    basecost,_ = checks.round_word(dict(zip(sites,values,strict=True)))
    passing = set()
    for bits in range(1<<len(chosen)):
        shifted = values.copy()
        for j,i in enumerate(chosen):
            if bits>>j & 1:
                shifted[i] = (shifted[i]+2)%4
        score = code.sums(shifted).count(2)
        cost,word = checks.round_word(dict(zip(sites,shifted,strict=True)))
        assert 100*score >= 51*len(slots) and cost==basecost and 32*cost<3*len(source)
        if decorated is not None:
            _physical_word(printed,source,kind,mapping,word,cost)
        passing.add(score)
    return len(source),agreement,len(chosen),sorted(passing),basecost


if __name__ == "__main__":
    rng = Random(25923)
    print("Actual and unfolded signed Walsh moments",
          [layer_moments(rows,l,rng) for rows,l in (([1,2,4,8,15,16,32],2),
                ([1,2,4,8,16,32,64,127,128],3),([1,2,3,4,5,6,7],1))],flush=True)
    print("Sparse and Johnson-range constants",radius_constants(),flush=True)
    print("Exactly reversible programmed syndrome phases",programmed_transversals(),flush=True)
    print("All supplied successes retained by a full target-one row basis",basis_extension(rng),flush=True)
    print("Diffuse passing Fourier support on the signed chain",
          [diffuse_native_control(n) for n in (1,2)],flush=True)
    print("Every positive-sector word on two independently hidden native prints",
          [diffuse_native_control(1,d) for d in (False,True)],flush=True)
