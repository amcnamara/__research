"""Check the exact noisy incidence test, its repair and two connected five-occurrence controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_seven_linear_filters_after_three_copy_erasures import noisy_dictator, read_cell_bank
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from decoding_old_witnesses_from_short_odd_outer_lists import clauses_by_component, odd_list_from_worlds
from repairing_disagreement_of_short_sat_lists import (
    best_slice_word, conflict_covers, decode_conflicting, incidence_disagreements,
)


def pair_determination():
    words = tuple((a,) for a in range(8)) + tuple(combinations(range(8), 3))
    by_pairs = {}
    for labels in words:
        marginals = []
        for a,b in combinations(range(3),2):
            parity = 0
            for x in labels:
                parity ^= 1 << (((x>>a)&1) | ((x>>b)&1)<<1)
            marginals.append(parity)
        assert tuple(marginals) not in by_pairs
        by_pairs[tuple(marginals)] = labels
    assert len(words) == 64
    return len(words), len(words)*(len(words)-1)//2


def exact_covers():
    rng = Random(6103)
    comparisons = 0
    for n in range(2,10):
        for _ in range(20):
            buckets = {}
            edges = set()
            for k in range(4):
                labels = {i:rng.randrange(3) for i in range(n) if rng.randrange(4)}
                classes = {}
                for i,t in labels.items():
                    classes.setdefault(t,[]).append(i)
                buckets[k] = classes
                edges.update((i,j) for i,j in combinations(sorted(labels),2) if labels[i]!=labels[j])
            mode, matching = conflict_covers(buckets)
            assert all(set(e)&mode and set(e)&matching for e in edges)
            optimum = next(k for k in range(n+1)
                           if any(all(i in t or j in t for i,j in edges) for t in combinations(range(n),k)))
            assert len(matching)<=2*optimum
            comparisons += 1
    return comparisons


def spectral_controls():
    # On two equally likely clauses sharing h variables the actual walk gap is h/3.
    rng = Random(903)
    runs = 0
    for h in (1,2,3):
        second = tuple(range(1,h+1)) + tuple(range(4,4+3-h))
        clauses = [(1,-2,3),tuple(-v for v in second)]
        for _ in range(45):
            data = {}
            for q in product(range(2),repeat=3):
                possible = []
                for z in range(512):
                    if all(any(((z>>(3*j+i))&1)==(v>0) for i,v in enumerate(clauses[r]))
                           for j,r in enumerate(q)):
                        possible.append(z)
                data[q]=tuple(rng.sample(possible,rng.choice((1,3))))
            d = incidence_disagreements(clauses,data)
            delta = d[0,1,2]
            assert all(delta>=F(h,3)*x for axes,x in d.items() if len(axes)<3)
            word, (n,mode,matched,kept) = decode_conflicting(clauses,data)
            assert F(n-kept,n) <= sum(3**len(axes)*val for axes,val in d.items() if len(axes)<3)
            assert len(omitted_rows(clauses,word))**3 <= n-kept
            runs += 6
    return runs


def folded_collision():
    # Nonlinear folded rights on five points of three actual ternary satisfaction domains.
    rng = Random(9331)
    rows = ((1,2,3),(-1,4,5),(2,4,6))
    contexts = ((0,1,2),(0,0,0),(1,0,0))
    # The left names must coincide across the contexts, including the final coordinate.
    chosen = ((0,0,0),(0,0,1),(0,0,1))
    assert len({tuple(abs(rows[r][k]) for r,k in zip(q,coords))
                for q,coords in zip(contexts,chosen)}) == 1
    checks = 0
    for trial in range(14):
        laws,rights,projections = [],[],[]
        for q,coords in zip(contexts,chosen):
            valid = [y for y in range(512) if all(
                any(((y>>(3*j+i))&1)==(lit>0) for i,lit in enumerate(rows[r]))
                for j,r in enumerate(q))]
            points = rng.sample(valid,5)
            pi = [sum(((y>>(3*j+k))&1)<<j for j,k in enumerate(coords)) for y in points]
            table = [rng.choice((-1,1)) for _ in range(16)]
            table += [-table[31-z] for z in range(16,32)]
            law = Counter()
            for mask in range(32):
                hat = sum(sign*(-1)**((mask&z).bit_count()%2) for z,sign in enumerate(table))
                if not hat:
                    continue
                assert mask.bit_count()%2
                proj = 0
                for i,pat in enumerate(pi):
                    if mask&(1<<i):
                        proj ^= 1<<pat
                law[proj] += F(hat*hat,32**2)
            assert sum(law.values())==1
            laws.append(law)
            rights.append(table)
            projections.append(pi)
        mixture = {a:sum(law[a] for law in laws)/3 for a in set().union(*laws)}
        collision=sum(p*p for p in mixture.values())
        agreement = []
        for f in range(256):
            raw=0
            for pi,table in zip(projections,rights):
                translate=sum(((f>>pat)&1)<<i for i,pat in enumerate(pi))
                raw+=sum(table[g]*table[g^translate] for g in range(32))
            raw=F(raw,3*32)
            fourier=sum(p*(-1)**((a&f).bit_count()%2) for a,p in mixture.items())
            assert raw==fourier
            agreement.append(abs(raw))
            checks+=1
        assert sum(x*x for x in agreement)/256==collision
        eps=(1-sum(agreement)/256)/2
        assert 1-collision<=4*eps*(1-eps)
    return checks


def ring(q):
    trip = [(3*i+1,3*i+2,3*i+3) for i in range(q)]
    return [row for i,t in enumerate(trip) for row in
            [t,t,t,t,(-t[2],*trip[(i+1)%q][:2])]]


def context_phase(q):
    clauses=ring(q)
    bank, _ = read_cell_bank(clauses)
    # The phase of the first answer depends on the half of the second clause's address.
    phase=(bank[0],bank[1])
    rows=list(product(range(5*q),repeat=3))
    data={r:odd_list_from_worlds(clauses,[(phase[int(r[1]//5>=q//2)],bank[0],bank[0])],r) for r in rows}
    d=incidence_disagreements(clauses,data)
    assert d[0,1,2]==F(64,225*q) and d[(0,)]==F(1,3)
    word,stats=decode_conflicting(clauses,data)
    assert stats[-1]<=len(rows)//2 and not omitted_rows(clauses,word)
    return q,stats,d[0,1,2],d[(0,)]


def hard_cells(q, enumerate_table=False):
    clauses=[]
    for i in range(q):
        rows=contradictory_source(shift=9*i)
        rows[-2]=(*rows[-2][:2],-(9*((i+1)%q)+8))
        clauses.extend(rows)
    assert set(Counter(abs(v) for row in clauses for v in row).values())=={5}
    assert len(tuple(clauses_by_component(clauses)))==1
    w={i:int((i-1)%9 in (0,1,2)) for i in range(1,9*q+1)}
    assert len(omitted_rows(clauses,w))==q
    local=[]
    for r,row in enumerate(clauses):
        z=sum(w[abs(v)]<<i for i,v in enumerate(row))
        local.append(z ^ int(r%15==12))
    inconsistent=0
    for a,b in product(range(len(clauses)),repeat=2):
        ax={abs(t):(local[a]>>j)&1 for j,t in enumerate(clauses[a])}
        inconsistent+=any(abs(t) in ax and ax[abs(t)]!=(local[b]>>j)&1 for j,t in enumerate(clauses[b]))
    assert inconsistent==8*q
    if enumerate_table:
        data={r:(sum(local[k]<<(3*j) for j,k in enumerate(r)),) for r in product(range(15*q),repeat=3)}
        d=incidence_disagreements(clauses,data)
        assert d[0,1,2]==1-(1-F(8,225))**3
        word,stats=decode_conflicting(clauses,data)
        assert stats[-1]==(14*q)**3 and len(omitted_rows(clauses,word))==q
    return q,1-(1-F(8,225*q))**3,1-(1-F(8,225))**3


def source_only_dirty_answers():
    rng=Random(10623)
    old=ring(4)
    rng.shuffle(old)
    bank,_=read_cell_bank(old)
    data={}
    missing=bad=0
    for question in product(range(len(old)),repeat=3):
        i,j,k=question
        if (3*i+5*j+k)%97==0:
            missing+=1
            continue
        if (i+2*j+7*k)%13==0:
            # Replace the genuine odd list by a locally valid singleton from other phases.
            data[question]=odd_list_from_worlds(old,[(bank[i%3],bank[j%3],bank[k%3])],question)
            bad+=1
        else:
            data[question]=odd_list_from_worlds(old,[(w,)*3 for w in bank],question)
    word,(n,mode,match,kept)=decode_conflicting(old,data)
    assert n-kept<=2*bad and n-kept>0 and not omitted_rows(old,word)
    assert match<=2*bad and len(old)**3-kept<=missing+2*bad
    slice_loss = len(omitted_rows(old, best_slice_word(old, tuple(data.items()))))
    return missing,bad,mode,match,kept,slice_loss,noisy_dictator(old,word)


if __name__=="__main__":
    print("Proper marginals fixing a short list and distinct pairs",pair_determination())
    print("Conflict covers against exhaustive optima",exact_covers())
    print("Exact categorical Poincare comparisons on actual conditional questions",spectral_controls())
    print("Raw nonlinear folded correlations against exact Fourier collisions",folded_collision())
    print("Connected phase example",context_phase(2),context_phase(4))
    print("Unconditioned and full-address disagreements on connected UNSAT cells",
          [hard_cells(q,q==1) for q in (1,2,8,32)])
    print("Dirty responses decoded from signed ring clauses, cyclic marks and both prints",source_only_dirty_answers())
