"""Recover the ternary affine system of Dense from unpinned diagonal forms.

Parameters are shuffled affine columns with bit zero the constant. Sites are
returned as the even form of each pair. Negative keys are private alphabets.
No original alphabet, circuit header, field space or packet order is used.
"""
from collections import Counter, defaultdict
from itertools import product

import networkx as nx

from counting_mixed_charge_degrees_on_affine_diagonals import splits, unmated
from hidden_charge_groups_from_repeated_plane_records import splits as join
from shared_integer_from_numbered_cubic_tables import Space


def controls(h):
    return {x for x,n in h.items()
            if x>=2 and x%2==0 and n==h.get(x^1) and n in (2,4,61)}


def matches(h, tags, bits, *, omit_miss_test=False):
    """Unordered tag matches keyed by the control event selecting them."""
    u = unmated(h)
    # A true ternary singleton on a half has at most four copies.
    repeated = {p for p in u if 2<=h[p]<=4}
    pieces = [(x,p) for x in tags for p in repeated if p^x in repeated]
    found = defaultdict(set)
    for b in bits:
        candidates = [[r for pair in splits(u,b^side) for r in pair]
                      for side in range(2)]
        for side,first in enumerate(candidates):
            t = b^side
            for r in first:
                for s in candidates[1-side]:
                    y = r^s
                    if y not in tags:
                        continue
                    for x,p in pieces:
                        if x!=y and (p==r or p^r in u):
                            if omit_miss_test or p^r^t not in u:
                                found[t].add(tuple(sorted((x,y))))
    return found


def planes(h, joiner):
    """Shared points give the exact incidence table, including fixed rotations."""
    tags = {x for x,n in h.items() if x>=2 and (n,h.get(x^1)) in ((5,1),(14,3))}
    pts = {x for x in unmated(h) if h[x]>=12}
    lines = nx.Graph()
    by_point = defaultdict(set)
    for x,p,q in join(tags,pts,pts,joiner):
        lines.add_edge(p,q)
        by_point[p].add(x)
        by_point[q].add(x)
    if set().union(*by_point.values()) != tags:
        raise ValueError("terminal without a line")
    for plane in nx.connected_components(lines):
        if len(plane)!=9:
            raise ValueError("wrong plane size")
        parallel = nx.Graph()
        values = [by_point[p] for p in plane]
        names = set().union(*values)
        for x in names:
            parallel.add_node(x)
            for y in names:
                if x<y and not any({x,y}<=s for s in values):
                    parallel.add_edge(x,y)
        alphabets = sorted(tuple(sorted(block)) for block in nx.connected_components(parallel))
        if list(map(len,alphabets))!=[3,3,3]:
            raise ValueError("wrong number of parallel lines")
        lookup = {x:(i,k) for i,a in enumerate(alphabets) for k,x in enumerate(a)}
        triples = {tuple(k for _,k in sorted(map(lookup.get,s))) for s in values}
        if len(triples)!=9 or not all(len(v)==3 for v in triples):
            raise ValueError("bad point readings")
        yield alphabets,triples


def equation(ids, readings):
    """Normalize at the first variable. Also used for two alphabets and a bit."""
    good = [(a,b,c) for a,b,c in product((1,2),(1,2),range(3))
            if all((x+a*y+b*z+c)%3==0 for x,y,z in readings)]
    if len(good)!=1:
        raise ValueError("no unique ternary equation")
    a,b,c = good[0]
    return {(ids[0],):1,(ids[1],):a,(ids[2],):b,():c}


def recover(forms, *, joiner=None, stats=None):
    """Use actual color labels only through their incidence with anonymous lines."""
    h = Counter(forms)
    bits = controls(h)
    keep = sorted(t for t in bits if h[t]!=2)
    basis = Space(3,keep)
    owner = {}
    uses = Counter()
    n = 0
    for sets,points in planes(h,joiner):
        n += 1
        labels = [-a[0] for a in sets]
        for i,a in zip(labels,sets,strict=True):
            uses[i] += 1
            for j,x in enumerate(a):
                if owner.setdefault(x,(i,j))!=(i,j):
                    raise ValueError("inconsistent alphabet")
        basis.add(equation(labels,points))
    if set(uses.values())-{1,2}:
        raise ValueError("improper number of incident planes")
    exposed = {x for x,(i,k) in owner.items() if uses[i]==1}
    tests = defaultdict(set)
    for t,pairs in matches(h,exposed,bits).items():
        for x,y in pairs:
            (i,a),(j,b) = sorted((owner[x],owner[y]))
            if i==j:
                raise ValueError("self match")
            tests[i,j,t&-2].add((a,b,1-(t&1)))
    if Counter(i for a,b,_ in tests for i in (a,b)) != Counter(
            {i:1 for i,k in uses.items() if k==1}):
        raise ValueError("unpaired boundary alphabet")
    for names,pairs in tests.items():
        if len(pairs)!=6:
            raise ValueError("incomplete shift")
        basis.add(equation(names,pairs))
    result = basis.on(keep) if keep else []
    if stats is not None:
        stats.update(entries=sum(h.values()), distinct=len(h), planes=n,
                     alphabets=len(uses), shifts=len(tests), rank=len(result))
    return result


def numbered(rows, q, ids, marker, bit):
    """Write even-form rows on actual numbered events at one requested trial.

    ids maps a chosen observed site form to the label for that event.
    """
    mapped = {x&-2:(j,x&1) for x,j in ids.items()}
    for row in rows:
        out = Counter()
        for key,z in row.items():
            if not key:
                out[()] += z
            elif key==(marker&-2,):
                out[()] += z*(bit^(marker&1))
            else:
                j,k = mapped[key[0]]
                out[j,] += z*(1-2*k)
                out[()] += z*k
        yield {k:v%q for k,v in out.items() if v%q}
