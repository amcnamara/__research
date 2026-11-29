"""Check odd XOR powers, both kinds of atom, finite port laws and arbitrary-depth backtraces."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import asin,pi
from random import Random

from arcsine_rounding_across_regular_matroid_triangles import (
    approach_feasible,best_compatible,means,odd_weights,signs,spread_pool,trace,transform,
)
from check_rank_perturbations_across_disjoint_balanced_tables import spaces
from check_signed_triangle_ports_on_a_graph_hub import BOND,CYCLES,cut_values
from decoding_a_signed_graph_hub_with_many_triangle_ports import EVEN


def xor_law(a,b):
    result = Counter()
    for x,p in a.items():
        for y,q in b.items():
            result[x^y] += p*q
    return result


def odd_tests():
    count = 0
    coeffs = odd_weights(5)
    for n in range(1,5):
        for code in spaces(n):
            den = sum(x+1 for x in code)
            law = {x:F(x+1,den) for x in code}
            square = xor_law(law,law)
            power = law
            mixture = Counter()
            for j,c in enumerate(coeffs):
                for x,p in power.items():
                    mixture[x] += c*p
                if j+1<len(coeffs):
                    power = xor_law(power,square)
            assert set(mixture)<=code and sum(mixture.values())==1
            raw = means(law,n)
            assert means(mixture,n)==tuple(transform(t,coeffs) for t in raw)
            count += n
    return count


def even_traces():
    trials = 0
    for freqs in product(range(5),repeat=4):
        total = sum(freqs)
        if not total:
            continue
        law = {m:F(f,total) for m,f in zip(EVEN,freqs)}
        avg = means(law,3)
        for mode,p in law.items():
            actual = (1+sum(a*b for a,b in zip(avg,signs(mode,3))))/4
            assert actual==p
            trials += 1
    a = {0:F(1,2),15:F(1,2)}
    b = {3:F(1,2),12:F(1,2)}
    assert means(a,4)==means(b,4) and not set(a)&set(b)
    return trials


def priced(code,width):
    vectors = [(x,signs(x,width)) for x in sorted(code)]
    def best(w):
        return min(vectors,key=lambda pair:sum(a*b for a,b in zip(w,pair[1])))[0]
    return best


def chain(owned0,pool0,owned1,pool1,n):
    pools,links,owned = [],[],[]
    cursor = 0
    for v in range(n):
        width,pool = (owned0,pool0) if v%2==0 else (owned1,pool1)
        physical = list(range(0 if v==0 else 3,width))
        if v+1<n:
            physical = [j for j in physical if j not in (3,4,5)]
        owned.append([(j,cursor+i) for i,j in enumerate(physical)])
        links.append(None if v==0 else (v-1,(3,4,5),(0,1,2)))
        cursor += len(physical)
        pools.append(pool)
    return pools,links,owned,cursor


def fractional_chain():
    # The regular simplex on five vertices has Gram off-diagonal -1/4.
    # Every actual K5 cut has <=6 of 10 edges, whereas the unrounded value is 25/4.
    left = [(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)]
    left.extend(e for e in combinations(range(5),2) if e not in left)
    cuts = {cut_values(left,z) for z in range(32)}
    assert max(x.bit_count() for x in cuts)==6<F(25,4)
    raw = F(-1,4)
    cycles = tuple(CYCLES)
    hamilton = [x for x in cycles if x.bit_count()==6]
    law = {x:F(15,16*len(hamilton)) for x in hamilton}
    law[0] = F(1,16)
    assert means(law,len(BOND))==(raw,)*9
    # Symmetric 2-versus-3 and 1-versus-4 cuts give means -1/5 and 1/5.
    t = transform(raw,odd_weights(12))
    assert F(-1,5)<t<F(1,5)
    count = 192
    pools = []
    for code,width in ((cuts,10),(cycles,9)):
        words,err = spread_pool((t,)*width,priced(code,width),count)
        assert sum(x*x for x in err)<=F(4*width,count)
        pools.append(words)
    rng = Random(54211)
    out = []
    for n in (1,2,3,19,111):
        bags,links,owned,size = chain(10,pools[0],9,pools[1],n)
        for target in ([1]*size,[rng.randrange(2) for _ in range(size)]):
            value,word,selected = best_compatible(bags,links,owned,target)
            assert value==sum(x!=b for x,b in zip(word,target))
            for i,(parent,above,below) in enumerate(links[1:],1):
                assert trace(selected[parent],above)==trace(selected[i],below)
            if n<=3:
                direct = min(sum(((w>>j)&1)!=target[e] for w,labels in zip(choice,owned) for j,e in labels)
                             for choice in product(*(set(p) for p in bags))
                             if all(trace(choice[parent],p)==trace(choice[i],q)
                                    for i,(parent,p,q) in enumerate(links[1:],1)))
                assert direct==value
        out.append((n,size,value))
    assert abs(float(t)-2*asin(float(raw))/pi)<.03
    return out


def relaxation_controls():
    # True primitive actions on these tiny bags let us audit the signed residual pricing independently.
    words = [(0,0),(0,1),(1,0),(1,1)]
    checked = 0
    for h in product((0,1),repeat=3):
        z = [(h[0],h[1]),(h[1],h[2])]
        def payoff(a,b):
            delta = F(a[1]-b[0])
            cost = F((a[0]!=h[0])+(a[1]!=h[1])+(b[1]!=h[2]),3)
            return (delta,-delta,cost)
        assert payoff(*z)==(0,0,0)
        def response(w):
            # A sum of two independent linear prices.
            def dot(a,b):
                return sum(x*y for x,y in zip(w,payoff(a,b)))
            a = min(words,key=lambda u:dot(u,(0,0)))
            b = min(words,key=lambda u:dot((0,0),u))
            return (a,b),payoff(a,b)
        for rounds in (1,8,72,256):
            actions,g = approach_feasible(response,3,rounds)
            assert len(actions)==rounds and sum(max(F(0),r)**2 for r in g)<=F(5,rounds)
            checked += rounds
    return checked


if __name__=="__main__":
    print("exact transformed code coordinates",odd_tests())
    print("all reconstructed even triangle probabilities",even_traces())
    print("fractional K5 / K3,3 chain bag counts, owned labels and errors",fractional_chain())
    print("separable weighted feasibility responses",relaxation_controls())
