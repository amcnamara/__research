"""Exact thinning, signed core volumes, named charged words and their physical completions."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_local_word_lists_at_balanced_pivots import signed_path
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from pivot_words_from_signed_minimal_conflict_volumes import (
    minimal_conflicts, native_volume_word, two_phase_word, volume_word,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def paths():
    return signed_path(3,1,2,True)+signed_path(3,1,4,False)+signed_path(3,1,6,False)


def exact_thinning():
    rows = [(i,a,b) for i,(a,b) in enumerate(paths(),1)]
    sites = list(range(1,8))
    events = minimal_conflicts(sites,rows,9)
    cores = [sum(1<<(p-1) for p in event) for event in events]
    assert set(cores)=={63,455}
    failures = [sum(all(y[abs(v)-1]==int(v<0) for v in (a,b))<<i for i,(_,a,b) in enumerate(rows))
                for y in product((0,1),repeat=7)]
    opt = [min((mask&f).bit_count() for f in failures) for mask in range(512)]
    assert opt[-1]==1
    checked = 0
    for p in (Q(1,16),Q(1,4),Q(1,2)):
        unit = p.denominator
        for active in range(512):
            m = active.bit_count()
            sub = active
            yes = 0
            while True:
                if opt[sub]==0:
                    yes += p.numerator**sub.bit_count()*(unit-p.numerator)**(m-sub.bit_count())
                if sub==0:
                    break
                sub = (sub-1)&active
            true = Q(yes,unit**m)
            avoid = (1-p**6)**sum((active&c)==c for c in cores)
            assert avoid<=true<=2**len(sites)*(1-p)**opt[active]
            if active==511:
                assert true==1-2*p**6+p**9>avoid
            checked += 1
    return checked,len(failures)*len(opt),Q(262017,262144)


def rook():
    pts = list(product(range(3),repeat=2))
    pairs,positive,negative = [],[],[]
    for i,j in combinations(range(9),2):
        axis = pts[i][0]==pts[j][0] or pts[i][1]==pts[j][1]
        (positive if axis else negative).append(len(pairs))
        pairs.append((i+1,j+1) if axis else (-i-1,-j-1))
    return pairs,positive,negative


def rook_symmetry():
    pairs,pos,neg = rook()
    pts = list(product(range(3),repeat=2))
    index = {v:i for i,v in enumerate(pts)}
    original = {frozenset((abs(a)-1,abs(b)-1)):int(a>0) for a,b in pairs}
    orbit = set()
    checked = 0
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==0:
            continue
        for r,s in pts:
            perm = [index[((a*x+b*y+r)%3,(c*x+d*y+s)%3)] for x,y in pts]
            colors = {value^original[frozenset(perm[i] for i in edge)] for edge,value in original.items()}
            if len(colors)==1:
                orbit.add(frozenset((perm[0],perm[1])))
                checked += len(original)
    assert len(orbit)==36 and len(pos)==len(neg)==18
    costs = Counter(sum(all(bits[abs(v)-1]==int(v<0) for v in pair) for pair in pairs)
                    for bits in product((0,1),repeat=9))
    assert costs=={8:252,9:168,11:72,14:18,18:2}
    return checked,len(orbit),costs


def printed_volume_family(cells, use_rook):
    if use_rook:
        template,pos,neg = rook()
        reps = 14
    else:
        if cells%2:
            raise ValueError("the three-path control uses an even number of cells")
        template = paths()
        reps = 1
    width = len(template)
    edge = lambda cell,i:1+(cell%cells)*width+i
    rows = []
    fresh = cells*width+1
    for cell in range(cells):
        for sign in (1,-1):
            for _ in range(reps):
                for i,(a,b) in enumerate(template):
                    v = fresh+abs(a)-1
                    w = fresh+abs(b)-1
                    rows.append((sign*edge(cell,i),v if a>0 else -v,w if b>0 else -w))
                fresh += max(abs(v) for pair in template for v in pair)
    correction = []
    if use_rook:
        for cell in range(cells):
            for j in range(0,18,3):
                correction.append([edge(cell+1,pos[j]), edge(cell,neg[j]), edge(cell,pos[j+1]),
                                   edge(cell,neg[j+1]), edge(cell,pos[j+2]), edge(cell,neg[j+2])])
    else:
        for cell in range(0,cells,2):
            for j in (0,3,6):
                correction.append([edge(cell+2,j),edge(cell,j+1),edge(cell,j+2),
                                   edge(cell+1,j),edge(cell+1,j+1),edge(cell+1,j+2)])
    used = Counter(p for block in correction for p in block)
    assert set(used.values())=={1} and len(used)==cells*width
    for block in correction:
        pairs = signed_path(3,fresh,fresh+1,True) + signed_path(3,fresh,fresh+3,False)
        rows.extend((-p,a,b) for p,(a,b) in zip(block,pairs))
        fresh += 5
    return pad(rows,range(1,cells*width+1),fresh)


def original_words():
    rng = Random(18271)
    results = []
    profiles = 0
    for use_rook,cells in ((False,2),(False,6),(True,2),(True,4)):
        ordinary,names = transformed(printed_volume_family(cells,use_rook),rng)
        model = ExteriorComponents(ordinary)
        assert nx.is_connected(model.interaction)
        assert all(len({abs(p) for p,_,_ in rows})==len(rows) for rows in model.by_component.values())
        s = len(ordinary)
        seen = []
        for p in (Q(1,4),Q(1,2),Q(2,3)):
            read = volume_word(ordinary,12,activity=p)
            assert all(read.pivots[abs(names[i])]==int(names[i]<0) for i in range(1,len(model.pivots)+1))
            assert set(map(abs, read.difference.values()))=={p**6}
            assert (read.cancelled_components==28*cells if use_rook else read.cancelled_components==0)
            assert read.loss==literal_score(ordinary,read.word)==(112*cells if use_rook else cells)
            seen.append(read.loss)
            profiles += len(read.difference)
        other,other_word = model.complete_pivots({v:1-x for v,x in read.pivots.items()},12)
        assert other==literal_score(ordinary,other_word)
        if use_rook:
            assert Q(read.loss,s)==Q(14,135)>Q(3,32) and Q(other,s)==Q(59,540)>Q(3,32)
            optimum,word = two_phase_word(ordinary,12)
            assert optimum==literal_score(ordinary,word)==0
        else:
            assert Q(read.loss,s)==Q(1,270)<Q(3,32)
            neighborhoods = [sum(any(-lit in rival for lit in core) for rival in read.unpaired_events)
                             for core in read.unpaired_events]
            assert max(neighborhoods)<=12
            assert Q(1,64)<=Q(1,16)*(1-Q(1,16))**max(neighborhoods)
        native = 0
        if cells==2:
            for decorated in (False,True):
                raw = [row for block in print_native(ordinary,decorated)[2] for row in block]
                physical,_ = transformed(raw,rng)
                for phase in ((False,True) if use_rook else (False,)):
                    cost,word = native_volume_word(physical,12,phase=phase)
                    assert cost==literal_score(physical,word)==(0 if phase else read.loss)
                    native += len(physical)
        results.append((use_rook,cells,s,seen[0],other,native))
    return results,profiles


def rational_bounds():
    eta,p,k = Q(1,2**25),Q(1,16),6
    marginal = 40*eta*Q(7,10)
    def actual(multiplicity):
        return (marginal+Q(7*multiplicity,300)*(2*p)**k/(1-p**k))/p
    assert actual(1)<Q(1,65000) and actual(15)<Q(1,28000)
    assert (1-p**k)*(Q(3,32)*p-marginal)>Q(1,172)
    assert (1-p**k)*((Q(1,4)-18*eta)*p-marginal)>Q(1,65)
    floor = Q(1,4096)
    thin = floor/16
    hidden = (marginal+Q(15,30)*12*Q(7,10)*(thin/floor)**k/(1-thin**k))/thin
    assert hidden<Q(72,1000)<Q(3,32)
    assert 40*eta*Q(7,10)<Q(3,32)*Q(1,100000)<Q(3,32)*Q(1,65536)
    return actual(1),actual(15),hidden


def prior_and_activity_checks():
    rng = Random(74118)
    case = volume_word(printed_volume_family(2,False),12)
    rows = tuple(sorted(set(case.unpaired_events)))
    names = sorted(case.pivots)
    graph = {r:[s for s in rows if any(-v in s for v in r)] for r in rows}
    checked = contained = 0
    for _ in range(24):
        bit_prior = {v:Q(rng.randrange(48,53),100) for v in names}
        copies = {r:rng.randrange(1,16) for r in rows}
        activities = {r:Q(rng.randrange(12,16),200) for r in rows}
        for core in rows:
            probability = prod(bit_prior[abs(v)] if v<0 else 1-bit_prior[abs(v)] for v in core)
            assert probability<=activities[core]*prod(1-activities[n] for n in graph[core])
        for lower in (Q(1,3),Q(1,4),Q(1,32),Q(1,4096)):
            weights = {r:copies[r]*lower**len(r) for r in rows}
            loads = Counter()
            for r,weight in weights.items():
                for v in r:
                    loads[v] += weight
            pins = {v:int(loads[v]>loads[-v]) for v in names}
            live = [r for r in rows if all(pins[abs(v)]==int(v<0) for v in r)]
            for v in names:
                touching = [r for r in live if v in r or -v in r]
                if not touching:
                    continue
                size = min(map(len,touching))
                literal = -v if pins[v] else v
                assert sum(weights[r]/len(r) for r in touching)<=loads[literal]/size
                assert loads[literal]<=loads[-literal]
                assert lower**size<=prod(1-activities[r] for r in rows if -literal in r)
            contained += len(live)
            checked += len(rows)
    assert contained
    return checked,contained


if __name__=="__main__":
    print("literal Harris thinning laws, exterior states, and joint success",exact_thinning(),flush=True)
    print("signed rook frame incidences, edge orbit and exact losses",rook_symmetry(),flush=True)
    print("certified unchanged-input fractions",rational_bounds(),flush=True)
    print("hidden priors, unequal multiplicities and named light-side charges",prior_and_activity_checks(),flush=True)
    print("ordinary and microscopic volume and phase words",original_words(),flush=True)
