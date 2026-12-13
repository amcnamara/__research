"""Identical propagation sizes on two regular correspondence graphs."""

from itertools import combinations,product
from random import Random

import networkx as nx

from reading_both_capacity_trials_at_a_hidden_switch import solve
from real_capacity_from_signed_selector_scopes import restrict,windows


def lift(g,r,k,good):
    assert not r%2 and (r//2)&(r//2-1)==0
    for i,j in sorted((min(u,v),max(u,v)) for u,v in g.edges):
        for a,b in product(range(r),repeat=2):
            sign = -1 if ((a&b)>>1).bit_count()+a+b & 1 else 1
            for z in range(k):
                yield (i,a,z),(j,b,z),(sign if good else 0)
    for i,a,z in product(sorted(g),range(r),range(k)):
        for step in ((1,2,4) if k==7 else (1,)):
            yield (i,a,z),(i,a,(z+step)%k),1


def file(g,r,k,seed,sign,negative=False):
    rng = Random(seed)
    z,s = 1,4
    rows = [tuple(-i if x else i for i,x in enumerate(v,1))
            for v in product((0,1),repeat=3) if any(v)]
    count = 4
    for active,good in ((s,not negative),(-s,False)):
        choices = {}
        for i in product(sorted(g),range(r),range(k)):
            a,b,c,y = range(count+1,count+5)
            count += 4
            row = [a,b,c]
            rng.shuffle(row)
            choices[i] = row
            rows.extend([(-active,a,y),(-y,b,c),(-y,active,z),(-y,-a,z)])
            rows.extend((active,-j,z) for j in (a,b,c))
            rows.extend((-j,-w,z) for j,w in combinations((a,b,c),2))
        for i,j,offset in lift(g,r,k,good):
            for a in range(3):
                rows.append((-choices[i][a],-choices[j][(a+offset)%3],z))
    tags = list(range(1,count+1))
    rng.shuffle(tags)
    rename = {i:x*rng.choice((-1,1)) for i,x in enumerate(tags,1)}
    rename[s]=abs(rename[s])*(1 if sign else -1)
    printed = [tuple(rng.sample([rename[abs(x)]*(1 if x>0 else -1) for x in c],3))
               for c in rows]
    rng.shuffle(printed)
    return printed,abs(rename[s])


def run():
    g = nx.Graph(nx.paley_graph(13))
    for sign,negative in product((0,1),repeat=2):
        rows,mark = file(g,4,7,773+2*sign+negative,sign,negative)
        status,word,receipt = solve(rows)
        print(len(rows),sign,negative,status,receipt,flush=True)
        assert receipt[0][1:]==receipt[1][1:]
        assert receipt[1-sign][0]=="strict"
        for b in (0,1):
            section,demands = windows(restrict(rows,{mark:b})[1])
            assert nx.is_connected(section)
            for triple in demands:
                assert not any(j in section[i] for i,j in combinations(triple,2))
            assert max(map(len,nx.find_cliques(section)))<=3
        if negative:
            assert status=="impossible" and word is None
        else:
            assert status=="verified" and word[mark]==sign
            assert receipt[sign][0]=="equality"


if __name__=="__main__":
    run()
