"""Integer enclosure for every ordering, five children and real activities in [0,1]."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

import networkx as nx
import numpy as np

from check_two_route_marker_odds_without_counting_prism_completions import flags
from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import (
    D,WIDTH,attenuate,both_absent,weighted_bounds,
)
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin


def frontier(grid,mode):
    """Delete contained intervals. A pair of arrays holds all surviving lower and upper ends."""
    d = grid
    assert d in (4096,8192)

    def retain(a,b):
        right = np.full(d+1,-1,dtype=np.int64)
        np.maximum.at(right,a,b)
        lower = np.flatnonzero(right>np.maximum.accumulate(np.r_[-1,right[:-1]]))
        return lower,right[lower]

    def scale(a,b):
        if mode=="unit":
            return a,b
        if mode=="dyadic":
            power = 1<<np.arange(d.bit_length(),dtype=np.int64)[:,None]
            return retain(a//power,(b+power-1)//power)
        assert mode=="continuous"
        # For j=floor(lambda*a), lambda<=min(1,(j+1)/a) if a>0.
        # When a=0 the single possible j=0 gets the full b.
        pos = np.maximum(a,1)
        best = np.zeros(a.max()+1,dtype=np.int64)
        for offset in range(0,len(best),256):
            j = np.arange(offset,min(len(best),offset+256),dtype=np.int64)[:,None]
            z = np.minimum(b,(b*(j+1)+pos-1)//pos)
            best[j[:,0]] = np.max(np.where(j<=a,z,0),axis=1)
        return retain(np.arange(len(best)),best)

    def widest(a,b):
        # Every cross-product fits signed int64. Ranks have at most d+1 entries.
        assert 2*d*d*(3*d)**2 < 2**63
        num,den,wit = 0,1,None
        for l,u in zip(a,b,strict=True):
            x,y = a+l,b+u
            p,q = d*(y-x),(d+x)*(d+y)
            for i in np.flatnonzero(p*den>q*num):
                if p[i]*den>q[i]*num:
                    num,den = int(p[i]),int(q[i])
                    wit = tuple(map(int,(l,u,a[i],b[i])))
        return F(num,den),wit

    level = scale(np.array([d//32]),np.array([d]))
    counts = [len(level[0])]
    for h in range(1,9):
        l,u = level
        a = b = np.array([d],dtype=np.int64)
        lengths = [(a,b)]
        for _ in range(5):
            a,b = retain(a[:,None]*d//(d+u),(b[:,None]*d+d+l-1)//(d+l))
            lengths.append((a,b))
        level = scale(*retain(*(np.concatenate(sub) for sub in zip(*lengths))))
        counts.append(len(level[0]))
        if h==7:
            seven = widest(*level)
    eight = widest(*level)
    print(grid,mode,counts,seven,eight)
    return counts[-1],seven,eight


def audit():
    n,_,unit = frontier(4096,"unit")
    assert n==704 and unit==(F(5885952,11803207),(239,3113,239,3113))
    n,_,dyadic = frontier(4096,"dyadic")
    assert n==1100 and dyadic==(F(5890048,11807781),(239,3115,239,3115))
    n,_,rough = frontier(4096,"continuous")
    assert n==1166 and rough==(F(740096,1478395),(237,3128,237,3128))
    assert rough[0]>F(1,2)
    n,seven,eight = frontier(D,"continuous")
    assert n==2363 and seven[0]>F(1,2)
    assert eight==(WIDTH,(480,6228,480,6228))
    assert WIDTH/2+F(2,1<<24)<F(1,4)


def direct(w,adj):
    total = empty = F(0)
    for mask in range(1<<len(w)):
        if any(mask>>v&1 and mask>>u&1 for v in adj for u in adj[v]):
            continue
        x = F(1)
        for v,t in w.items():
            if mask>>v&1:
                x*=t
        total+=x
        if not mask&3:
            empty+=x
    return empty/total


def covers():
    assert attenuate(1,D,F(1,1<<2000))==(0,1)
    rng = Random(3410)
    tests = 0
    for size in range(2,11):
        for _ in range(16):
            g = nx.Graph()
            g.add_nodes_from(range(size))
            g.add_edge(0,1)
            for u,v in combinations(g,2):
                if g.degree(u)<6 and g.degree(v)<6 and rng.randrange(2):
                    g.add_edge(u,v)
            extra = {v:rng.randrange(0 if g.degree(v) else 2,4) for v in g}
            contacts = [(0,1)]*2 + list(g.edges)*2
            contacts.extend((v,) for v in g for _ in range(extra[v]))
            tr = flags(contacts)
            activity = {v:F(1,1<<extra[v]) for v in g}
            default = direct(activity,g.adj)
            for mark in range(3):
                row = weighted_bounds(tr,mark)
                if mark==0:
                    assert row.kind=="00"
                    assert row.refined[0]<=default<=row.refined[1]
                    assert row.refined[1]-row.refined[0]<=WIDTH
                try:
                    a,b = RoutedLatin(tr,mark).counts()
                except ValueError as err:
                    assert "no pendant or twin" in str(err)
                else:
                    assert row.refined[0]<=F(b,a+b)<=row.refined[1]
            # General rational weights independently of what the calibrated files supply.
            w = {v:F(rng.randrange(int(v<2),18),17) for v in g}
            exact = direct(w,g.adj)
            adj = {v:set(g[v]) for v in g}
            for depth in (0,1,3,8):
                lo,hi = both_absent(w,adj,(0,1),depth)
                assert lo<=exact<=hi
                if depth==8:
                    assert hi-lo<=WIDTH
            tests+=1
    print("exhaustive small ground sums",tests)


if __name__=="__main__":
    audit()
    covers()
