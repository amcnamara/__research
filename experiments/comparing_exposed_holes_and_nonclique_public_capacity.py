"""Blind signed trial. Generator metadata is used only after acquisition."""

from itertools import combinations,product
from random import Random

import networkx as nx

from real_capacity_from_signed_selector_scopes import complete,restrict,test,windows


def draw(g,seed,sign):
    rng = Random(seed)
    z,s = 1,4
    rows = [tuple(-i if x else i for i,x in enumerate(v,1))
            for v in product((0,1),repeat=3) if any(v)]
    count = 4
    if g is None:
        vertices = range(4)
    else:
        vertices = sorted(g)
    choices = {}
    for i in vertices:
        a,b,c,y = range(count+1,count+5)
        count += 4
        choices[i] = a,b,c
        rows.extend([(-s,a,y),(-y,b,c),(-y,s,z),(-y,-a,z)])
        rows.extend((s,-j,z) for j in (a,b,c))
        rows.extend((-j,-k,z) for j,k in combinations((a,b,c),2))
    for i,j in (combinations(vertices,2) if g is None else g.edges):
        rows.extend((-u,-v,z) for u,v in zip(choices[i],choices[j]))
    tags = list(range(1,count+1))
    rng.shuffle(tags)
    rename = {i:x*rng.choice((-1,1)) for i,x in enumerate(tags,1)}
    rename[s]=abs(rename[s])*(1 if sign else -1)
    printed = [tuple(rng.sample([rename[abs(x)]*(1 if x>0 else -1) for x in c],3))
               for c in rows]
    rng.shuffle(printed)
    return printed,abs(rename[s]),{abs(v):int(v<0) for v in rename.values()}


def first():
    for host in (None,nx.hoffman_singleton_graph()):
        for sign in (0,1):
            rows,mark,truth = draw(host,94+sign,sign)
            status,answer,calls = complete(rows)
            assert status=="verified" and truth==answer
            assert test(rows,{mark:sign})==("Hall" if host is None else "spectrum")
            print("clauses, sign, trial calls",len(rows),sign,calls)
            a = restrict(rows,{mark:sign})[1]
            assert a and not restrict(rows,{mark:1-sign})[1]
            h,groups = windows(a)
            print(len(h),len(groups),nx.number_connected_components(h))


if __name__=="__main__":
    first()
