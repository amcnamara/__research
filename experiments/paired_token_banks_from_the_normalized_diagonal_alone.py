"""Signed token directions from the normalized charge labels with no pair graph."""
from collections import Counter, defaultdict
from itertools import combinations

from reading_both_charges_from_normalized_diagonals_alone import (
    fixed_shift, token_rows, zero_side)


def split_ledger(unmated, rows, sites, first):
    """Recognize the link and collision records by their affine expressions.
    Row coordinates omit one leaf, since all leaves XOR to one.
    """
    basis = {}
    def reduce_column(value, tags=0):
        while value>=2:
            pair = basis.get(value.bit_length())
            if pair is None:
                break
            src,w = pair
            value ^= src
            tags ^= w
        return value,tags

    def add(value, tag):
        x,y = reduce_column(value,tag)
        assert x>=2
        basis[x.bit_length()] = x,y

    n = len(sites)
    width = n-3
    singletons = {}
    for i,x in enumerate(sites):
        add(x,1<<i)
    for r,row in enumerate(rows):
        for j,x in enumerate(row[:-1]):
            add(x,1<<(n+r*width+j))
            singletons[r,1<<j] = (first[x],0)
        singletons[r,(1<<width)-1] = (first[row[-1]],1)

    mask = (1<<width)-1
    links = {}
    pairs = set()
    colors = set()
    for a in unmated:
        flip,word = reduce_column(a)
        if flip>=2:
            colors.add(a)
            continue
        site = word&((1<<n)-1)
        rem = word>>n
        hits = []
        while rem:
            r = ((rem&-rem).bit_length()-1)//width
            block = (rem>>(r*width))&mask
            hit,opposite = singletons[r,block]
            hits.append((r,hit))
            flip ^= opposite
            rem ^= block<<(r*width)
        if site:
            assert len(hits)==1 and site.bit_count()==1
            r,hit = hits[0]
            assert hit not in links
            links[hit] = r,site.bit_length()-1,flip
        else:
            assert len(hits)==2 and flip==1
            pairs.add(tuple(sorted(h for _,h in hits)))
    return colors,links,pairs


def orientations(n, rows, constraints):
    """Recover the absolute bank signs and the whole-group reversals."""
    graph = defaultdict(list)
    for r,i,w in constraints:
        graph[i].append((n+r,w))
        graph[n+r].append((i,w))
    stack = [0]
    labels = {0:0}
    while stack:
        x = stack.pop()
        for y,w in graph[x]:
            a = labels[x]^w
            if y in labels:
                assert labels[y]==a
            else:
                stack.append(y)
                labels[y] = a
    assert len(labels)==n+len(rows)
    reverse = [labels[i] for i in range(n)]
    side = [labels[n+r] for r in range(len(rows))]
    if sum(reverse)%30:
        reverse,side = [x^1 for x in reverse],[x^1 for x in side]
    assert sum(reverse)%30==0 and 2*sum(side)==len(rows)
    return reverse,side


def paired_received(forms,marker,*,evidence=None):
    p = Counter(forms)
    first = {}
    for i,f in enumerate(forms):
        first.setdefault(f,i)
    sites = [f for f,c in p.items()
             if f>=2 and c>=16 and p[f^1]>=16 and first[f]<first[f^1]]
    n = len(sites)
    k = (n-13)//2
    assert k>=45 and k%15==0 and n==2*k+13
    assert Counter(p[f] for f in sites)==Counter({k:2*k,k+1:13})
    assert all(p[f]==p[f^1] for f in sites)
    leaves = [f for f,c in p.items() if f>=2 and (c,p[f^1]) in
              ((k+5,1),(k+6,1),(k+8,4),(k+9,4))]
    rows = token_rows(leaves)
    assert len(rows)==2*k and all(len(r)==n-2 for r in rows)
    unmated = {f for f in p if f>=2 and not p[f^1]}
    colors,links,pairs = split_ledger(unmated,rows,sites,first)
    assert len(links)==len(leaves)

    ends = {f for f in p if f>=2 and (p[f],p[f^1])==(12,4)}
    heavy = {u for u in colors if p[u]>=2}
    left = {x:v for x in ends if (v:=[u for u in heavy if u^x in heavy])}
    aux = ends,colors,left
    if evidence is not None:
        evidence.update(terminals=ends, unmated=colors, shifts={})
    def zero(f):
        (side,hit), = [(s,h) for s in range(2) if (h:=zero_side(p,aux,f^s))]
        if evidence is not None:
            evidence['shifts'][f] = hit[:2]
        return side  # f^side is the raw zero event
    raw = [zero(f) for f in sites]
    bzero = zero(marker)
    kappa = fixed_shift(p)
    h,sign = orientations(n,rows,[(r,i,flip^raw[i]) for r,i,flip in links.values()])
    oriented = {name:(r,i,sign[r]) for name,(r,i,_) in links.items()}
    classes = defaultdict(list)
    destinations = defaultdict(set)
    for name,(r,i,s) in oriented.items():
        classes[i,s].append(name)
        destinations[r].add(i)
    assert all(len(destinations[r])==n-2 for r in range(len(rows)))
    local = {tuple(sorted(pair)) for g in classes.values() for pair in combinations(g,2)}
    assert local<=pairs
    remote = pairs-local
    assert all(oriented[u][1]!=oriented[v][1] and oriented[u][2]!=oriented[v][2]
               for u,v in remote)
    assert Counter(x for pair in remote for x in pair)==Counter(oriented.keys())

    # Count the effective bits, possibly complemented to make the first term positive.
    side = [1^a^b for a,b in zip(raw,h)]
    reverse = side[0]
    terms = tuple((first[f],int(a==reverse)) for f,a in zip(sites,side))
    answer = {}
    for trial in range(2):
        b = trial^bzero^1
        offset = n+b+kappa if reverse else -b-kappa
        residue = (offset%3,offset%5)
        answer[trial] = (b,residue,[v for v in range(k,n-k+1) if (v-offset)%15==0])
    return kappa,terms,h,oriented,local,remote,answer
