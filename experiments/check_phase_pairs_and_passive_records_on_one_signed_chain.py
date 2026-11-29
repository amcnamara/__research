"""Signed moment estimators and physically distinct Fourier laws on one input."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_even_output_directions_and_modal_signed_subsystems import mixed_chain
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from estimating_fourier_agreement_from_paired_signed_star_queries import (
    flat_moment_trial, moment_order, weighted_moment_trial,
)
from grouped_tree_selection import rank
from identifying_the_binary_even_outputs_of_signed_mod_four_stars import EvenOutputCode
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


def moment_identities(rng):
    tested = 0
    for n in range(1,5):
        count = 1<<n
        checks = [(rng.randrange(1,count),rng.randrange(2)) for _ in range(5)]
        for kind in range(3):
            a = [(rng.choice((-1,1)),0) if kind==0 else
                 (0,0) if kind==1 and s%3==0 else (rng.randrange(-3,4),rng.randrange(-2,3))
                 for s in range(count)]
            weights = [re*re+im*im for re,im in a]
            normal = sum(weights)
            if normal==0:
                a[0] = (1,0)
                weights[0] = normal = 1
            law = []
            for x in range(count):
                energy = sum(sum((-1)**parity(x&s)*a[s][j] for s in range(count))**2 for j in range(2))
                law.append(F(energy,count*normal))
            assert sum(law)==1
            marks = [F(sum(parity(v&x)==t for v,t in checks),len(checks)) for x in range(count)]
            def visibility(s,t):
                den = weights[s]+weights[t]
                return F(2*(a[s][0]*a[t][0]+a[s][1]*a[t][1]),den) if den else F(0)
            signed_shift = {0:F(1)}
            for k in range(5):
                total = F(0)
                for u,coefficient in signed_shift.items():
                    pair = sum(F(weights[s]+weights[s^u],2*normal)*visibility(s,s^u) for s in range(count))
                    raw = F(sum(a[s][0]*a[s^u][0]+a[s][1]*a[s^u][1] for s in range(count)),normal)
                    assert pair == raw and all(abs(visibility(s,s^u))<=1 for s in range(count))
                    total += coefficient*pair
                exact = sum(p*v**k for p,v in zip(law,marks))
                assert total==exact
                updated = Counter()
                for u,coeff in signed_shift.items():
                    for v,t in checks:
                        updated[u] += coeff/(2*len(checks))
                        updated[u^v] += (-1)**t*coeff/(2*len(checks))
                signed_shift = dict(updated)
                tested += 1
            sample_mass = lambda source:source.choices(range(count),weights=weights)[0]
            draws = [weighted_moment_trial(checks,2,sample_mass,visibility,rng) for _ in range(600)]
            assert abs(sum(draws)/len(draws)-sum(p*v*v for p,v in zip(law,marks)))<F(1,5)
            if kind==0:
                samples = [flat_moment_trial(checks,2,lambda r:r.randrange(count),lambda x:a[x][0],rng)
                           for _ in range(600)]
                assert abs(F(sum(samples),len(samples))-sum(p*v*v for p,v in zip(law,marks)))<F(1,5)
    order = moment_order(F(51,100),F(1007,2000),F(1,16))
    assert F(51,100)**order/16>=4*F(1007,2000)**order
    return tested,order


def two_centers(cells):
    rows,groups = mixed_chain(cells)
    bank = {v:((i%2) if i<30 else 0) for a,_ in groups for i,v in enumerate(a)}
    result = []
    usable = []
    for pos in range(0,len(rows),30):
        star = rows[pos:pos+30]
        if not all(abs(u) in bank and abs(v) in bank for _,u,v in star):
            result.extend(star)
            continue
        n = [0,0]
        overall = 1 if star[0][1]>0 else -1
        for j,(p,u,v) in enumerate(star):
            x,y = abs(u),abs(v)
            relative = 1 if u*v>0 else -1
            sign = 1
            side = j//15
            if (bank[x]==bank[y])==(relative==1):
                wanted = n[side]%2
                n[side] += 1
                sign = 1 if bank[x]==wanted else -1
            result.append((p,overall*sign*x,overall*sign*relative*y))
        usable.append(min(n))
    assert min(usable)>=13
    return result,groups,bank


def code_for(checks):
    names = {v:i+1 for i,v in enumerate(checks.sites)}
    slots = [[(1 if v>0 else -1)*names[abs(v)] for v in checks.slots[p]] for p in checks.pivots]
    return EvenOutputCode(slots,len(names))


def bands(cells):
    rows,groups,adverse = two_centers(cells)
    model = SignedFourChecks(rows)
    code = code_for(model)
    plus,_ = code.modal_subsystem()
    minus = plus.copy()
    for i,v in enumerate(model.sites):
        if v in adverse:
            minus[i] = 1 if adverse[v] else 3
    candidates = []
    directions = []
    for i,v in enumerate(model.sites):
        if v in adverse:
            continue
        column = sum(((row>>i)&1)<<p for p,row in enumerate(code.binary))
        if rank(directions+[column])>len(directions):
            candidates.append(i)
            directions.append(column)
            if len(candidates)==2*cells:
                break
    assert len(candidates)==2*cells
    laws = []
    for winner,center in ((True,plus),(False,minus)):
        profiles = set()
        costs = set()
        for bits in range(1<<len(candidates)):
            colors = center.copy()
            for j,i in enumerate(candidates):
                if bits>>j&1:
                    colors[i]=(colors[i]+2)%4
            profile = tuple(code.sums(colors))
            for complement in range(1<<cells):
                values = dict(zip(model.sites,colors,strict=True))
                for j,(a,_) in enumerate(groups):
                    if complement>>j&1:
                        for v in a:
                            values[v]=(values[v]+2)%4
                cost,_ = model.round_word(values)
                assert (32*cost<3*len(rows))==winner
                costs.add(cost)
            assert (100*profile.count(2)>=51*len(profile))==winner
            if not winner:
                assert 2*profile.count(2)<=len(profile)
            profiles.add(profile)
        assert len(profiles)==4**cells
        laws.append((profiles,costs))
    index = next(i for i in range(len(code.rows))
                 if all(p[i]==2 for p in laws[0][0]) and all(p[i]==0 for p in laws[1][0]))
    assert all(not (u>>index)&1 for u in directions)
    return rows,model.pivots,laws


def phase_masking():
    checks = 0
    for j in (1,2,3):
        width = 1<<j
        # The last bit distinguishes the two centers and is outside the quotient.
        words = list(product(range(width),range(width),range(2)))
        def dot(a,b):
            return parity(a[0]&b[0])^parity(a[1]&b[1])^(a[2]&b[2])
        salt = [(v.bit_count()+v//3)%2 for v in range(width)]
        signs = [(-1)**(parity(a&b)^salt[b]) for a,b,_ in words]
        for center in (0,1):
            amplitudes = [s*(-1)**(center*w[2]) for s,w in zip(signs,words)]
            for t in words:
                coeff = F(sum(a*(-1)**dot(w,t) for w,a in zip(words,amplitudes)),len(words))
                assert coeff**2==(F(1,width**2) if t[2]==center else 0)
                checks+=1
        # Flip the sign just where a selected quotient fiber and the last bit are both one.
        fraction = F(1,width)
        patched = [(-1)**int(w[1]==0 and w[2]==1) for w in words]
        good_mass = sum(F(sum(z*(-1)**dot(w,t) for w,z in zip(words,patched)),len(words))**2
                        for t in words if t[2])
        assert good_mass==fraction and F(patched.count(-1),len(words))==fraction/2
    return checks


def physical(rng):
    rows,pivots,laws = bands(1)
    outcomes = []
    for decorated in (False,True):
        native = print_native(rows,decorated)[2]
        hidden,old = transformed([r for packet in native for r in packet],rng)
        del native
        source,kind,mapping = recover_printed_junctions(hidden)
        model = SignedFourChecks(source)
        code = code_for(model)
        named = {abs(mapping[p]):i for i,p in enumerate(model.pivots)}
        order = [named[abs(old[p])] for p in pivots]
        groups = []
        for winner,(profiles,_) in zip((True,False),laws):
            costs = []
            for profile in sorted(profiles):
                equations = [(code.rows[i],v//2) for i,v in zip(order,profile)]
                coeff,_ = binary_system(equations,len(model.sites)+len(code.kernel))
                assert coeff is not None
                colors = dict(zip(model.sites,code.colors(coeff),strict=True))
                cost,word = model.round_word(colors)
                assert (32*cost<3*len(rows))==winner
                _physical_word(hidden,source,kind,mapping,word,cost)
                costs.append(cost)
            groups.append(costs)
        outcomes.append((len(hidden),groups))
    return outcomes


if __name__=="__main__":
    rng=Random(714561)
    print("Flat and nonflat paired moments and finite separating order",moment_identities(rng),flush=True)
    print("Flat spectra and removal of a rare passing band",phase_masking(),flush=True)
    rows,_,out = bands(2)
    print("Two spectral bands on one two-cell source",
          len(rows),[(len(ps),min(p.count(2) for p in ps),max(p.count(2) for p in ps),sorted(cs))
                     for ps,cs in out],flush=True)
    print("All profile representatives scored on two hidden native prints",physical(rng),flush=True)
