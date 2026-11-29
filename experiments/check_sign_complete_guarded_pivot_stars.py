"""Test the four-cell guard, its quantitative extraction, and the two complete printers."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from critical_bias_of_independent_exterior_components import bank_cost
from packing_extreme_pivot_profiles import H0, PackingPivots
from polarizing_a_subset_of_the_named_pivots import MarkedPivots
from sign_complete_guarded_pivot_stars import cell_mask, decode_guarded_word, decoded_native_word, guarded_rows
from small_components_of_the_balanced_exterior import ExteriorComponents


SIBLINGS = tuple(product(range(2),range(4)))
GAP = Q(2827113262629833,1441151880758558720)


def admissible(labels, error, guards=True):
    """Endpoint probabilities in units of 1/256, tested by interval intersection."""
    for bank,guard in product(range(2),range(1+int(guards))):
        low = [0]*4
        high = [256]*4
        for (h,s),label in zip(SIBLINGS,labels):
            i = cell_mask(s,h,bank,guard)
            lo,hi = (64,64) if not label else ((0,0) if label==1+bank else (64,256))
            low[i] = max(low[i],lo-error)
            high[i] = min(high[i],hi+error)
        if any(a>b for a,b in zip(low,high)) or not sum(low)<=256<=sum(high):
            return False
    return True


def label_tests():
    classifications = []
    labels = tuple(product(range(3),repeat=8))
    target = {tuple([0]*8)} | {tuple(1+(flip^(s.bit_count()%2)) for h,s in SIBLINGS)
                               for flip in range(2)}
    for error in (0,8,31,32):
        found = {v for v in labels if admissible(v,error)}
        assert target <= found and ((found==target)==(error<32))
        classifications.append((error,len(found)))
    # One honest distribution on a whole triangle: all ones or any one zero.
    atoms = (7,6,5,3)
    for a,b in ((0,1),(1,2),(2,0)):
        table = [sum(((x>>a&1)+2*(x>>b&1))==i for x in atoms) for i in range(4)]
        assert table==[0,1,1,2] and table[0]+table[3]==table[1]+table[2]
        missing = tuple(1 if s==0 else 2 if s==3 else 0 for h,s in SIBLINGS)
        assert missing not in target and admissible(missing,0,False)
        for bank in range(2):
            for (h,s),label in zip(SIBLINGS,missing):
                mass = table[cell_mask(s,h,bank,False)]
                assert (mass==1 if not label else mass==0 if label==1+bank else mass>=1)
    return len(labels),classifications


def rounding_tests():
    rng = Random(271753)
    for rep in range(480):
        typ = rep%3
        row = []
        for i in range(30):
            q = Q(1,4) if not typ else (Q(0) if i//15==typ-1 else Q(rng.randrange(7,29),28))
            if rng.randrange(8)==0:
                q = Q(rng.randrange(29),28)
            row.append(q)
        low = [max(0,1-4*q) for q in row]
        high = [max(0,(4*q-1)/3) for q in row]
        masses = [prod(1-a-b for a,b in zip(low,high))]
        for start in (0,15):
            masses.append(prod(low[i] if start<=i<start+15 else 1-low[i] for i in range(30)))
        e = 1-sum(masses)
        assert sum(x*y for j,x in enumerate(masses) for k,y in enumerate(masses) if j!=k)<=e
        label = max(range(3),key=masses.__getitem__)
        assert 1-masses[label]<=3*e
        deficit = sum(max(0,Q(1,4)-q) for q in row)/30
        price = bank_cost(tuple(row[:15]),tuple(row[15:]))/30
        assert price-H0*(1-8*deficit)>=GAP*e
        distance = sum(abs(q-Q(1,4)) if not label else
                       q if i//15==label-1 else max(0,Q(1,4)-q) for i,q in enumerate(row))/30
        assert distance<=3*e and abs(int(label!=0)-8*deficit)<=8*distance
    assert GAP>Q(1,600) and H0<Q(1,10)
    assert 1+(8+2045*7680)*1620 < 10**11
    return rep+1


def realized_tables(template, rows, marks):
    old = ExteriorComponents(tuple(template.rows(half=14)),14)
    law = MarkedPivots(old,marks)
    assert not law.leaks
    tables = {}
    count = 8*template.pivots
    for p,a,b in old.rows:
        # Read a common fair root per marked class, then take the actual named pair.
        roots = sorted({law.root[a],law.root[b]})
        t = [Q(0)]*4
        for bits in product(range(2),repeat=len(roots)):
            word = dict(zip(roots,bits))
            x = law.base[a]^word[law.root[a]]
            y = law.base[b]^word[law.root[b]]
            t[x+2*y] += Q(1,2**len(roots))
        tables[count+2*a,count+2*b] = t
    biased = 0
    for p in range(1,template.pivots+1):
        for bank in range(2):
            first = count+1+8*(p-1)+4*bank
            if p not in marks:
                t = [Q(1,4)]*4
            else:
                t = [Q(0)]*4
                parity = law.orientation[p]^bank
                t[2*parity] = Q(1,3)
                t[1+2*(1^parity)] = Q(2,3)
                assert t[1]+t[3]!=Q(1,2)
                biased += 1
            tables[first,first+2] = t
    banks = {}
    for p,a,b in rows:
        table = tables[abs(a),abs(b)]
        banks.setdefault(abs(p),([],[]))[p<0].append(table[(a<0)+2*(b<0)])
    cost = deficit = total = Q(0)
    for pos,neg in banks.values():
        cost += bank_cost(tuple(pos),tuple(neg))
        total += sum(pos)+sum(neg)
        deficit += sum(max(0,Q(1,4)-q) for q in pos+neg)
    f = Q(len(marks),template.pivots)
    assert cost==len(rows)*H0*(1-f) and total==Q(len(rows),4) and deficit==len(rows)*f/8
    return len(rows),biased


def honest_words():
    inputs = [[(0,0,0),(0,1,1),(1,0,1),(1,1,0)],
              [(0,0,0),(0,1,1),(1,0,1),(1,1,1)],
              [(0,0,0),(0,1,1),(0,2,2),(1,0,1),(2,0,2)],
              [(0,0,0),(1,1,1),(2,2,2)]]
    rng = Random(135303)
    gauges = cells = native = rate_rows = biased = 0
    for j,triples in enumerate(inputs):
        template = PackingPivots(triples)
        parents = template.pivots
        for copies in (1,2):
            rows = tuple(guarded_rows(template.rows(half=14),parents,copies))
            model = ExteriorComponents(rows)
            assert nx.is_connected(model.interaction)
            assert all(len(rs)==len({abs(p) for p,_,_ in rs}) for rs in model.by_component.values())
            assert sum(map(len,model.sites.values())) <= len(rows)//(4*copies)
            rates = {}
            for _,a,b in rows:
                rates.setdefault((abs(a),abs(b)),[0]*4)[int(a<0)+2*int(b<0)] += 1
            assert all(len(set(t))==1 for t in rates.values())
            for _ in range(3):
                received,_ = transformed(rows,rng)
                assert literal_score(received,decode_guarded_word(received))==0
                gauges += len(rows)
            for _ in range(20):
                word = {v:rng.randrange(2) for pair in rates for v in pair}
                assert 4*sum(word[abs(a)]==(a<0) and word[abs(b)]==(b<0) for _,a,b in rows)==len(rows)
                cells += len(rows)
            if copies==1:
                leaves = {len(triples)+2+3*i for i in range(template.doubletons)}
                for marks in (set(),{1},leaves|{1}):
                    n,b = realized_tables(template,rows,marks)
                    rate_rows += n
                    biased += b
                if j==0:
                    for decorated in (False,True):
                        printed = [row for part in print_native(rows,decorated)[2] for row in part]
                        received,_ = transformed(printed,rng)
                        assert literal_score(received,decoded_native_word(received))==0
                        native += len(printed)
    r = (2**25+159)//160
    assert r==209716 and Q(1,4*r)<=Q(40,2**25)<Q(1,4*(r-1))
    return gauges,cells,rate_rows,biased,native


if __name__ == "__main__":
    print("signed sibling labels and four tolerance counts",label_tests(),flush=True)
    print("unrestricted rounded bank prices and splice checks",rounding_tests(),flush=True)
    print("received gauge rows, total demands, named rates, biased guards, microscopic rows",
          honest_words(),flush=True)
