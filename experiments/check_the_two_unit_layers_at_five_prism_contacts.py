"""Verify the five-contact fixed label against ungrouped choices and strip counts."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from random import Random

import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import (
    ExactPaths,allsets,insist_failure,paths)
from exact_counts_from_competing_prism_path_bounds import orbit_cut
from one_inactive_distribution_at_five_closed_prism_contacts import FiveContacts
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler
from two_closed_orbits_beside_four_prism_contacts import (
    JointRatios,all_markers,endpoint)
from two_closed_endpoints_beside_five_prism_contacts import (
    FiveClosed,L,U,Q,R,S,WIDTH,certificate,compare,unit)


def old_mixtures():
    # The two normalized choices in the old relaxation. No graph asserted.
    for h,r,high,low in (
            (4,F(886,1000),(2*L,2*U),(F(1,32),S/32)),
            (5,F(691,1000),(2*(2/Q-1),F(2)),(F(1,16),S/16))):
        k = R**h
        p = r/(r+k*(1-r))
        assert (1-p)*r==p*(1-r)*k
        width = 1/(1+high[0]*p+low[0]*(1-p))-1/(1+high[1]*r+low[1]*(1-r))
        assert width>F(1,2)
        print("relaxed only, other contacts, spread, width",h,float(k),float(width))


def atlas():
    # Arbitrary positive multiplicities, even on masks that need not occur together.
    rng = Random(791)
    stats = Counter()
    for g in nx.graph_atlas_g():
        if len(g)<2 or len(g)>6:
            continue
        ratios = JointRatios({v:set(g[v]) for v in g})
        sets = tuple(allsets(g))
        for edge in g.edges():
            ports = set(edge)
            front = rng.sample(sorted(g),min(5,len(g)))
            for count in {len(front),rng.randrange(len(front)+1)}:
                seen = frozenset(front[:count])
                weights = Counter({frozenset():1,seen:2})
                for _ in range(6):
                    weights[frozenset(v for v in seen if rng.randrange(2))]+=1
                lo,hi = compare(ratios,seen,edge,weights)
                a,b = [sum(n*sum(s.isdisjoint(d|extra) for s in sets)
                           for d,n in weights.items()) for extra in (ports,set())]
                assert lo<=F(a,b)<=hi and hi-lo<=WIDTH
                stats[len(seen-ports)]+=1
    print("arbitrary-suffix comparisons by remaining deletions",sorted(stats.items()))


def all_masks():
    # At order seven the entire complement of the edge can be the contact set.
    # Test all 32 keys with different multiplicities, outside the path promise.
    checked = 0
    for g in nx.graph_atlas_g():
        if len(g)!=7 or not g.edges:
            continue
        edge = max(g.edges,key=lambda e:sum(g.degree[v] for v in e))
        seen = frozenset(g)-set(edge)
        weights = {frozenset(v for j,v in enumerate(sorted(seen)) if mask>>j&1):mask+1
                   for mask in range(32)}
        ratios = JointRatios({v:set(g[v]) for v in g})
        lo,hi = compare(ratios,seen,edge,weights)
        a = b = 0
        for chosen in allsets(g):
            contribution = sum(n for d,n in weights.items() if chosen.isdisjoint(d))
            b += contribution
            if chosen.isdisjoint(edge):
                a += contribution
        assert lo<=F(a,b)<=hi and hi-lo<=WIDTH
        checked += 1
    assert checked==1043
    print("seven vertices, maximum degree-sum edge, all masks",checked)


def direct(g,ids):
    # The X and Y paths have only orbit contacts. W can have any suffix
    # when either X or Y is forced full. The empty boundary forces all off.
    sets = tuple(allsets(g))
    keys = [set()]
    for on in ids[:2]:
        for k in range(len(ids[2])+1):
            keys.append(set(on)|set(ids[2][k:]))
    counts = Counter()
    for key in keys:
        for chosen in sets:
            if chosen.isdisjoint(key):
                counts[1 if 0 in chosen else 2 if 1 in chosen else 0]+=1
    return tuple(counts[j] for j in range(3))


def labels(source,ids,reference=None,exact=True):
    h = paths(source,ids)
    offset01 = list(source.edges()).index((0,1))
    first = 3*(1+len(sum(ids,()))+offset01)
    assert len(set(sum(ids,())))==5
    for offset in range(2):
        idx = 9*(h.n+first)+offset
        insist_failure("at most four",lambda: all_markers(h.triples,idx))
        insist_failure("one moving",lambda: FiveContacts(h.triples,idx))
        if max(map(lambda v:len(source[v]),source))>=6:
            insist_failure("degree-five",lambda: PathSampler(h.triples,idx))
        s = FiveClosed(h.triples,idx)
        assert s.keys.total()==1+2*(len(ids[2])+1)
        assert len(s.contacts-set(s.ports))==len(set(sum(ids,()))-{0,1})
        if exact:
            baseline = ExactPaths(h.triples,idx)
            counts = [sum(row.size for row in baseline.rows if row.required>>i&1)
                      for i in s.ports]
            a,b = baseline.counts
            assert (a if offset else b,*counts)==reference
            assert (b if offset else a)==sum(counts)
        if reference is not None:
            prob = F(reference[0],sum(reference))
            assert s.absence[0]<=prob<=s.absence[1]
            assert s.interval[0]<=(1-prob if offset else prob)<=s.interval[1]
        assert s.absence[1]-s.absence[0]<=WIDTH
    touch = defaultdict(set)
    for path,v in s.delete:
        touch[v].add(path)
    cut = orbit_cut(s.adj,s.disabled,touch)[0].bit_count()
    return len(h.triples),cut,s


def cases():
    for edges,ids in (
            ([(0,1),(1,2),(3,4)],((0,3,5),(2,),(4,5))),
            ([(0,1),(1,2),(3,4)],((0,3),(2,),(4,1))),
            ([(0,1),(0,2),(1,3),(4,5),(5,6)],((2,4),(3,6),(5,6))),
            ([(0,1),(0,2),(1,2),(3,4),(4,5)],((3,1),(4,2),(5,3,1,2)))):
        g = nx.Graph(edges)
        g.add_nodes_from(set(sum(ids,())))
        ref = direct(g,ids)
        n,cut,s = labels(g,ids,ref)
        print("labels, remaining deletions, exact both vacant and singletons, interval",
              n,len(s.contacts-set(s.ports)),ref,tuple(map(float,s.absence)))
    huge = paths(nx.complete_graph(8),((0,1),(2,),(3,4)))
    insist_failure("degree",lambda: FiveClosed(huge.triples,9*(huge.n+18)))
    many = paths(nx.cycle_graph(6),((2,3),(4,5),(0,1)))
    insist_failure("at most five",lambda: FiveClosed(many.triples,9*(many.n+21)))


def refine():
    # Degrees of the five branches after the other marked endpoint is deleted.
    # Both extra inequalities are needed by an actual key at the old stopping depths.
    g = nx.MultiGraph([(0,1)])
    for j in range(2,9):
        g.add_edges_from([(0 if j<=6 else 1,j)]*2)
    for j,d in enumerate((0,2,4,4,4),2):
        for _ in range(d):
            g.add_edges_from([(j,len(g))]*2)
    rr = JointRatios({v:set(g[v]) for v in g})
    (x,y),(p,q) = [endpoint(rr,j,{1-j}) for j in (0,1)]
    assert y>224*x*x and q>F(4,5)*p+F(71,100)
    a,b = unit(rr,0,{1}),unit(rr,1,{0})
    assert a==(y,y) and b==(p,p)
    ids = ((2,9),(10,11),(12,2))
    n,cut,s = labels(g,ids,exact=False)
    assert s.ratios.stats["refined"]>=2 and not s.disabled
    ref = ExactPaths(s.source,s.marker)
    assert s.interval[0]<=F(ref.counts[1],sum(ref.counts))<=s.interval[1]
    print("labels, cut, old odds, tightened, refinements, XOR",
          n,cut,tuple(float(r) for r in (x,y,p,q)),a,b,s.ratios.stats["refined"],ref.counts)


def grid(n):
    g = nx.convert_node_labels_to_integers(nx.grid_2d_graph(n,n),ordering="sorted")
    mid = n*(n//2)+n//2
    g.add_edges_from([(mid,mid-n-1),(mid,mid+n+1)])
    return g


def strip(n,blocked):
    # Independent row DP. Sum over available predecessor columns by the subset transform.
    banned = [0]*n
    for v in blocked:
        banned[v//n] |= 1<<(v%n)
    size = 1<<n
    slots = [j for j in range(size) if not (j&(j<<1))]
    last = [0]*size
    last[0] = 1
    middle = n//2
    for i in range(n):
        for j in range(n):
            step = 1<<j
            for start in range(0,size,2*step):
                for k in range(start,start+step):
                    last[k+step] += last[k]
        row = [0]*size
        for mask in slots:
            if mask&banned[i]:
                continue
            reject = mask
            if i in (middle,middle+1) and mask>>i&1:
                reject |= 1<<(i-1)
            row[mask] = last[size-1-reject]
        last = row
    return sum(last)


def grids():
    for n in (5,6,9,12,20):
        g = grid(n)
        ids = ((n-1,n*n-1),(2*n-1,n*n-n),(n*n-n-1,n-1))
        ref = None
        if n<=12:
            keys = [set()]+[set(on)|set(ids[2][k:]) for on in ids[:2] for k in range(3)]
            v,i,j,b = [sum(strip(n,key|e) for key in keys)
                       for e in ({0,1},{1},{0},set())]
            assert i+j-v==b
            ref = v,i-v,j-v
        size,cut,s = labels(g,ids,ref,n<=6)
        assert cut>=(n//2)**2 and s.ratios.stats["refined"]>=1
        print("grid, labels, actual cut, endpoint refinements, strip vacancy, interval",
              n,size,cut,s.ratios.stats["refined"],
              float(F(ref[0],sum(ref))) if ref else "not evaluated",tuple(map(float,s.absence)))


if __name__=="__main__":
    print("corners",certificate(),"width",WIDTH)
    old_mixtures()
    cases()
    refine()
    grids()
    atlas()
    all_masks()
