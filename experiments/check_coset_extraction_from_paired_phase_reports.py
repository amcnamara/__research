"""Recover whole Fourier cosets with two uniform phase reads before native verification."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from random import Random

from check_phase_pairs_and_passive_records_on_one_signed_chain import bands, code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from estimating_fourier_agreement_from_paired_signed_star_queries import favorable_coset_word, heavy_cosets
from grouped_tree_selection import insert
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


def passive_distance():
    checked = 0
    for bins in (2,4):
        for n in range(1,6):
            words = list(product(range(2*bins),repeat=n))
            conflict = 0
            for sample in words:
                seen = {}
                for label in sample:
                    key,bit = divmod(label,2)
                    if key in seen and seen[key]!=bit:
                        conflict += 1
                        break
                    seen[key] = bit
            # Count sequences on each bin that use at most one of its two signs.
            valid = [1]+[0]*n
            for _ in range(bins):
                valid = [sum(comb(k,i)*valid[k-i]*(2 if i else 1) for i in range(k+1)) for k in range(n+1)]
            assert F(conflict,len(words)) == 1-F(valid[n],(2*bins)**n)
            assert F(conflict,len(words)) <= F(n*(n-1),4*bins)
            checked += 1
    return checked


def mixed_prefixes(rng):
    def sign(s):
        prefer = s&3 == 0
        return -1 if prefer and s&8 else 1
    def paired(u,rng):
        s = rng.getrandbits(4)
        return sign(s)*sign(s^u)
    heavy = sorted(heavy_cosets([8,4],F(1,5),0.01,paired,rng))
    assert heavy == [0,1]
    tests = 0
    for _ in range(100):
        center = rng.getrandbits(14)
        dirs = [rng.getrandbits(14) for _ in range(4)]
        ensemble = [center]
        for direction in dirs:
            ensemble.extend([v^direction for v in ensemble])
        selected = favorable_coset_word(center,dirs)
        assert selected in ensemble and len(ensemble)*selected.bit_count() >= sum(v.bit_count() for v in ensemble)
        tests += 1
    return heavy,tests


def prepare_reader(model):
    code = code_for(model)
    pivots = {}
    basis = [i for i,v in enumerate(code.rows) if insert(pivots,v)]
    def restrict(output):
        return sum(((output>>i)&1)<<j for j,i in enumerate(basis))
    # These components are recognized by their 62-named exterior shore.
    visible = {v for members in model.model.sites.values() if len(members)==62 for v in members}
    ambient = []
    projected = []
    pivots = {}
    for i,v in enumerate(model.sites):
        if v in visible:
            direction = sum(((row>>i)&1)<<j for j,row in enumerate(code.binary))
            if insert(pivots,restrict(direction)):
                ambient.append(direction)
                projected.append(restrict(direction))
                if len(ambient)==2:
                    break
    assert len(ambient)==2
    _,ann = binary_system([(v,0) for v in projected],len(basis))
    return code,basis,restrict,ambient,projected,ann


def recover_profile(code,basis,ambient,ann,read_pair,rng):
    labels = heavy_cosets(ann,F(4,5),0.01,read_pair,rng)
    assert len(labels)==1
    prefix = labels[0]
    character,_ = binary_system([(u,(prefix>>j)&1) for j,u in enumerate(ann)],len(basis))
    coeff,_ = binary_system([(code.rows[i],(character>>j)&1) for j,i in enumerate(basis)],
                            code.variables+len(code.kernel))
    output = sum(parity(coeff&r)<<i for i,r in enumerate(code.rows))
    selected = favorable_coset_word(output,ambient)
    lifted,_ = binary_system([(row,(selected>>i)&1) for i,row in enumerate(code.rows)],
                             code.variables+len(code.kernel))
    return selected,code.colors(lifted)


def physical(rng):
    source,oldpivots,laws = bands(1)
    results = []
    for decorated in (False,True):
        packets = print_native(source,decorated)[2]
        hidden,old = transformed([r for packet in packets for r in packet],rng)
        del packets
        rows,kind,mapping = recover_printed_junctions(hidden)
        model = SignedFourChecks(rows)
        code,basis,restrict,ambient,projected,ann = prepare_reader(model)
        named = {abs(mapping[v]):i for i,v in enumerate(model.pivots)}
        order = [named[abs(old[p])] for p in oldpivots]
        summary = []
        for expected,(band,_) in zip((True,False),laws):
            # The oracle alone receives this center. The extractor knows only the two public directions.
            profile = min(band)
            output = sum((v//2)<<i for i,v in zip(order,profile))
            center = restrict(output)
            salt = [rng.randrange(2) for _ in range(2)]
            def read(s):
                first,last = [parity(s&b) for b in projected]
                return (-1)**(parity(s&center)^(first&last)^salt[last])
            def pair(u,source_rng):
                s = source_rng.getrandbits(len(basis))
                return read(s)*read(s^u)
            selected,colors = recover_profile(code,basis,ambient,ann,pair,rng)
            assert (100*selected.bit_count()>=51*len(code.rows))==expected
            cost,word = model.round_word(dict(zip(model.sites,colors,strict=True)))
            assert (32*cost<3*len(rows))==expected
            _physical_word(hidden,rows,kind,mapping,word,cost)
            summary.append((len(ann),selected.bit_count(),cost))
        results.append((len(hidden),summary))
    return results


if __name__=="__main__":
    rng=Random(376102)
    print("Exact passive transcript distances",passive_distance(),flush=True)
    print("Heavy quotient atoms and affine conditional expectations",mixed_prefixes(rng),flush=True)
    print("Physical words recovered from paired oracle calls alone",physical(rng),flush=True)
