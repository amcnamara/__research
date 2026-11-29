"""Exact star prices, dense mixed sources, perfect moments and full native word tests."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from cubic_imbalance_extremal_sources import covariance_chain
from gaussian_decoding_of_perfect_clause_covariances import gaussian_source_word
from independent_repairs_of_mixed_clause_grams import (
    apply_independent, construct_printed, expected_minimum, repair_covariance_chain,
    repair_plan, signed_gains,
)
from matched_components_at_the_clause_cutoff import margin_bound, plan as previous_plan
from mixed_nae_rounding_at_the_original_clause_cutoff import constraints, feasible_vectors
from pricing_sampled_majority_after_mixed_rounding import derandomize, sampled_price


def binomial_minimum(a,b):
    return F(sum(min(i,j)*comb(a,i)*comb(b,j)*3**(a+b-i-j)
                 for i in range(a+1) for j in range(b+1)),4**(a+b))


def star_controls():
    prices = {}
    tests = 0
    for d in range(1,43):
        candidates = []
        for a in range(d+1):
            result = expected_minimum([1]*a,[1]*(d-a))
            assert result == binomial_minimum(a,d-a)
            candidates.append(result/d)
            tests += 1
        prices[d] = max(candidates)
        assert prices[d] == candidates[d//2]
    assert max(prices[d] for d in range(1,30)) == prices[29] < F(3,32) < prices[30]
    return tests, prices[29], prices[30]


def dense_source(groups,degree,*,paired_slots=0,period=1,width=32):
    """Three mutually distinct names per affine row; tags select regular subsets of slots."""
    if width not in (4,8,32) or not (1<=degree<=width) or groups%period:
        raise ValueError("invalid bit width, pivot degree or paired group period")
    # Multiplication by X modulo a binary polynomial with f(0)=f(1)=1.
    low = 5 if width==32 else 3
    linear = [((x<<1)%width) ^ (low if x & (width//2) else 0) for x in range(width)]
    assert len(set(linear))==width and len({v^x for x,v in enumerate(linear)})==width
    names, forms, rows, paired, pivots = {}, {}, [], [], []
    def site(name, axis, offset=0):
        value = len(names)+1
        names[name] = value
        forms[value] = axis,offset
        return value
    for i in range(groups):
        for x in range(width):
            site(("A",i,x),(1 << (width.bit_length()-1+i)) | x)
            site(("B",i,x),(1 << (width.bit_length()-1+groups+i)) | x)
    for i,j in product(range(groups),repeat=2):
        for z in range(width):
            axis = forms[names["A",i,0]][0] ^ forms[names["B",j,0]][0] ^ z
            pivots.append(site(("C",i,j,z),axis,1))
    if paired_slots:
        for i,x in product(range(groups),range(width)):
            site(("Z",i,x),*forms[names["A",i,x]])
    for i,j in product(range(groups),repeat=2):
        toggle = (i+j)%2
        for x in range(width):
            a = names["A",i,x]
            for k in range(degree):
                y = k ^ linear[x]
                b, c = names["B",j,y], names["C",i,j,x^y]
                h = int(k < degree//2)
                signs = (toggle^h,toggle,h)
                rows.append(tuple(-v if neg else v for v,neg in zip((a,b,c),signs)))
                if k < paired_slots and (j-i)%period == 0:
                    z = names["Z",i,x]
                    row = (a,-z,b)
                    paired.extend((row,tuple(-v for v in row)))
    return rows+paired,names,forms,pivots


def check_attainable(rows, forms, rng):
    axes = set(a for a,_ in forms.values())
    assert 0 not in axes
    for row in rows:
        records = [forms[abs(v)] for v in row]
        if len({axis for axis,_ in records}) == 3:
            assert records[0][0]^records[1][0]^records[2][0] == 0
            assert sum(offset^(v<0) for (_,offset),v in zip(records,row)) % 2 == 1
        else:
            assert any(records[i][0]==records[j][0] and
                       (records[i][1]^(row[i]<0))!=(records[j][1]^(row[j]<0))
                       for i,j in combinations(range(3),2))
    bits = max(axes).bit_length()
    seeds = range(1<<bits) if bits<=8 else [rng.getrandbits(bits) for _ in range(20)]
    words = []
    for seed in seeds:
        word={v:((seed&a).bit_count()%2)^offset for v,(a,offset) in forms.items()}
        assert literal_score(rows,word) == 0
        words.append(word)
    if bits<=8:
        for a,b in combinations(forms,2):
            if forms[a][0]!=forms[b][0]:
                assert set(Counter((w[a],w[b]) for w in words).values()) == {len(words)//4}
    return len(words)*len(rows)


def chain_controls(rng):
    rows, parts, bridges = covariance_chain((3,4,4,3,4),4)
    shuffled, names = transformed(rows,rng)
    scores = []
    for trial in range(80):
        raw = gaussian_source_word((3,4,4,3,4),parts,bridges,0,rng)
        if trial==0:
            raw = {v:0 for v in raw}
        hidden = {abs(name):raw[v]^(name<0) for v,name in names.items()}
        before = literal_score(shuffled,hidden)
        after,gain = repair_covariance_chain(shuffled,hidden)
        assert literal_score(shuffled,after)==0 and gain==before
        scores.append(gain)
    return len(scores),max(scores),sum(scores)


def generic_checks(rng):
    for rows in (((1,2,7),(1,2,-7)), ((1,2,3),(-1,-2,-3))):
        plan = repair_plan(rows)
        word,score,mean = plan.deterministic()
        assert score == mean == literal_score(rows,word) == 0
        assert set(word)=={abs(v) for row in rows for v in row}
    for n in range(1,7):
        rowset = tuple(((-1 if j%2 else 1),2*j+2,2*j+3) for j in range(n))
        actual=0
        for bits in product(range(2),repeat=2*n):
            outside=dict(enumerate(bits,2))
            actual+=min(literal_score(rowset,{**outside,1:b}) for b in (0,1))
        assert F(actual,4**n)==binomial_minimum((n+1)//2,n//2)
    checks = 0
    for _ in range(75):
        rows = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,10),3))
                for _ in range(rng.randrange(3,17))]
        model = repair_plan(rows)
        if model is None:
            continue
        word,score,average = model.deterministic()
        assert score==literal_score(rows,word)<=average
        roots = {r for r,_ in model.frames.values()}-{model.reference}
        exterior=sorted(roots-set(model.stars))
        if len(exterior)<=10:
            exact=0
            for bits in product(range(2),repeat=len(exterior)):
                fixed=dict(zip(exterior,bits))
                completed=model.finish(fixed)
                exact+=literal_score(rows,completed)
                before=dict(completed)
                for v in model.stars:
                    before[v]=rng.randrange(2)
                repaired,_=apply_independent(rows,before,model.stars)
                assert literal_score(rows,repaired)==literal_score(rows,completed)
                checks+=1
            assert F(exact,2**len(exterior))==average
    return checks


def dense_controls(rng):
    outputs,absorption,native = [],0,0
    for groups,d,p,w in ((2,4,0,4),(2,4,2,4),(2,8,2,8),(2,29,0,32),(2,29,2,32),(2,30,0,32)):
        raw,names,forms,pivots = dense_source(groups,d,paired_slots=p,width=w)
        old=previous_plan(raw)
        if d>=8:
            assert len(old.kept)==len(old.kept_core)==len(old.unpaired) and old.penalty==0
            assert margin_bound(old) is None
        absorption += check_attainable(raw,forms,rng)
        shuffled,perm=transformed(raw,rng)
        model=repair_plan(shuffled,degree_limit=d)
        assert model is not None and len(model.stars)==len(pivots)
        word,score,price=model.deterministic()
        exact=len(pivots)*binomial_minimum(d//2,(d+1)//2)
        assert price==exact and literal_score(shuffled,word)==score
        outputs.append((groups,d,p,len(raw),price/len(raw),score))
        if (w,d,p) in ((4,4,0),(4,4,2),(32,29,2)):
            for decorated in (False,True):
                blocks=print_native(shuffled,decorated)[2]
                printed,_=transformed([r for block in blocks for r in block],rng)
                full,spent,baseline=construct_printed(printed,degree_limit=d)
                assert literal_score(printed,full)==spent<=baseline==exact
                assert 32*spent<3*len(raw)
                native+=len(printed)
    return outputs,absorption,native


def negative_controls(rng):
    rows,names,forms,pivots=dense_source(2,4,width=4)
    oldsites=sorted(forms)
    graph={v:set() for v in oldsites}
    for row in rows:
        for a,b in combinations(map(abs,row),2):
            graph[a].add(b)
            graph[b].add(a)
    moves=0
    for _ in range(90):
        word={v:rng.randrange(2) for v in oldsites}
        gains=signed_gains(rows,word)
        before=literal_score(rows,word)
        for v in oldsites:
            changed=dict(word)
            changed[v]^=1
            assert gains[v]==before-literal_score(rows,changed)
            moves+=1
        order=oldsites.copy()
        rng.shuffle(order)
        selected=set()
        for v in order:
            if gains[v]>0 and graph[v].isdisjoint(selected):
                selected.add(v)
        after,saved=apply_independent(rows,word,selected)
        assert saved==sum(gains[v] for v in selected)
        cap=before-sum(max(0,x) for x in gains.values())
        assert literal_score(rows,after)>=cap
        for v in oldsites:
            changed=dict(word)
            changed[v]^=1
            cap2=literal_score(rows,changed)-sum(max(0,x) for x in signed_gains(rows,changed).values())
            assert abs(cap-cap2)<=7*sum(v in map(abs,row) for row in rows)
    tests,_=constraints(rows[:4])
    vectors,iteration=feasible_vectors(tests,F(1,16),step_cap=1)
    assert iteration==0 and all(sum(a*b for a,b in zip(vectors[i],vectors[j]))==0
                                for i,j in combinations(vectors,2))
    p=binomial_minimum(15,15)/30
    period=64
    margin=p-F(3,32)*(1+F(2,30*period))
    groups=1<<25
    D=32*groups**2*30
    adjustment=8*groups*(isqrt(90*groups)+1)
    excess=margin*D-adjustment
    assert excess>margin*D/2
    return moves,margin,excess/D


def sampled_majority_controls():
    rows=((1,2,3),(-1,-2,4),(1,4,5),(-1,3,-5),(2,4,5))
    tests,ref=constraints(rows)
    plant=next(dict(enumerate(bits,1)) for bits in product(range(2),repeat=5)
               if not literal_score(rows,dict(enumerate(bits,1))))
    names=list(range(1,ref+1))
    vectors={v:tuple(int(v==u) for u in names)+(1-2*plant.get(v,0),) for v in names}
    assert all(len(test)==4 for test in tests)
    atoms=(-1,1)
    comparisons=0
    for k in (1,2,3):
        for prefix in ((),(-1,),(1,-1),(-1,1,1)):
            expected=optimum=0
            suffixes=0
            for rest in product(atoms,repeat=len(vectors[ref])-len(prefix)):
                z=prefix+rest
                hom={v:int(sum(a*b for a,b in zip(vector,z))<0) for v,vector in vectors.items()}
                raw={v:hom[v]^hom[ref] for v in plant}
                requests=[]
                for row in rows[:-1]:
                    eligible=all(raw[abs(v)]==(v<0) for v in row[1:])
                    requests.append((1 if row[0]>0 else -1) if eligible else 0)
                costs=[literal_score(rows,{**raw,1:bit}) for bit in (0,1)]
                optimum+=min(costs)
                # Convolve independent scalar samples rather than joint sign patterns.
                distribution=Counter({0:1})
                for _ in range(k):
                    nxt=Counter()
                    for value,count in distribution.items():
                        for demand in requests:
                            nxt[value+demand]+=count
                    distribution=nxt
                expected+=F(sum(count*costs[int(value>=0)] for value,count in distribution.items()),
                            len(requests)**k)
                suffixes+=1
                comparisons+=1
            proxy=sampled_price(rows,{1},vectors,ref,atoms,k,prefix)
            assert proxy==expected/suffixes and 0<=proxy-F(optimum,suffixes)
            assert (proxy-F(optimum,suffixes))**2*k<=len(rows)**2
        repaired,initial=derandomize(rows,{1},vectors,ref,atoms,k)
        assert literal_score(rows,repaired)<=initial
    return comparisons


def two_shore_fourier_controls():
    q=4
    signs=[tuple(1-2*(w>>x&1) for x in range(q)) for w in range(1<<q)]
    records=0
    for fixed in signs:
        spectrum=[sum(v*(-1 if (x&a).bit_count()%2 else 1) for x,v in enumerate(fixed))
                  for a in range(q)]
        best=max(sum(fixed[x]*g[y]*h[x^y] for x,y in product(range(q),repeat=2))
                 for g,h in product(signs,repeat=2))
        assert best==q*max(map(abs,spectrum))
        records+=len(signs)**2
    full=[tuple(-v if b else v for v,b in zip((x+1,q+y+1,2*q+(x^y)+1),corner))
          for x,y in product(range(q),repeat=2) for corner in product(range(2),repeat=3)
          if sum(corner)%2==0]
    for bits in product(range(2),repeat=3*q):
        wrong=sum((bits[x]^bits[q+y]^bits[2*q+(x^y)])==0 for x,y in product(range(q),repeat=2))
        assert literal_score(full,dict(enumerate(bits,1)))==wrong
    return records,len(full)*(1<<(3*q))


if __name__=="__main__":
    rng=Random(346101)
    print("All star prices and the 29/30 boundary",star_controls(),flush=True)
    print("Original covariance repairs including every bridge",chain_controls(rng),flush=True)
    print("Independent conditional prices and literal improvements",generic_checks(rng),flush=True)
    print("Dense pure and mixed joins, perfect-word scores, native rows",dense_controls(rng),flush=True)
    print("Adaptive gains, mixed lower margin, finite deviation",negative_controls(rng),flush=True)
    print("Sampled majority histograms and two-shore character optima",sampled_majority_controls(),
          two_shore_fourier_controls(),flush=True)
