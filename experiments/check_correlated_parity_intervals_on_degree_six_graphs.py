"""Outward-rounded proof for every legal tree of the indicated depth and smaller finite checks."""

from fractions import Fraction as F
import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import comparison
from check_opposed_centers_on_growing_prism_graphs import observed_layers
from parity_of_correlated_occupations_on_a_numbered_prism import MarkedShore, affine_mark, bounds
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def maximal_intervals(pairs):
    """A containing interval weakens all subsequent inequalities."""
    right={}
    for l,u in pairs:
        right[l]=max(right.get(l,0),u)
    high=0
    for l,u in sorted(right.items()):
        if u>high:
            high=u
            yield (l,u)


def profile():
    D=4096
    S=[(D//32,D)]
    for depth in range(1,13):
        A=[(D,D)]
        allpairs=A.copy()
        for i in range(1,6):
            A=list(maximal_intervals((x*D//(D+u), (y*D+D+l-1)//(D+l))
                                     for x,y in A for l,u in S))
            allpairs+=A
            if i==4:
                four=list(maximal_intervals(allpairs))
        S=list(maximal_intervals(allpairs))
        if depth==11:
            stretch=max(F(D+u,D+l) for l,u in S)
    slope=max(F(u-5*l,D) for l,u in S)
    path=max(F(63*u+64*D,63*u+128*D)-F(32*l+2*D,32*l+35*D) for l,u in four)
    print("intervals, four, intercept, stretch, path width",len(S),len(four),slope,stretch,path)
    assert slope<F(46,100) and stretch<F(5,3) and path<F(999,2000)
    # hi=5s+.92 bounds the two-vertex sum. Verify width by discriminant.
    z=F(999,2000)
    A,B,C=5*z,F(173,25)*z-4,F(48,25)*z-F(23,25)
    assert A>0 and 4*A*C>B**2
    assert F(5,3)**4==F(25,9)**2 and F(25-9,25+9)<z
    assert F(63,65)**23<z<F(63,65)**22


def two_sides():
    for power in (1,8):
        job=comparison(nx.complete_bipartite_graph(2,6),1,power,bounded=False).job
        law,old,rows=observed_layers(job)
        mass={}
        for side in old:
            shore=MarkedShore(law,side,rows)
            S,b=affine_mark(shore,1<<job.probe[0],job.probe[1])
            assert not S and b not in mass
            mass[b]=ThreeFillShore(law,side,rows).count
        assert F(mass[1],sum(mass.values()))==F(67,67+2**power)
        print("K2,6, logical opposite constants",power,mass)


def all_small():
    tested=accepted=0
    for g in nx.graph_atlas_g():
        if not 1<=len(g)<=6:
            continue
        independent=[t for t in range(1<<len(g))
                     if all(not(t>>i&t>>j&1) for i,j in g.edges())]
        for s in range(1<<len(g)):
            marks=frozenset(i for i in g if s>>i&1)
            l,u=bounds(g,marks)
            p=F(sum((s&t).bit_count()%2 for t in independent),len(independent))
            assert 0<=l<=p<=u<=1
            accepted+=u-l<=F(999,2000)
            tested+=1
    print("all through six",tested,accepted)
    g=nx.cycle_graph(815)
    assert bounds(g,frozenset(g))[1]-F(1,2)<F(1,4)
    # Packing only, without pricing the interaction, is insufficient here.
    g=nx.path_graph(4)
    l,u=bounds(g,frozenset((0,1,3)))
    assert u-l>F(1,2)
    print("three marks in P4, packing alone",l,u)


if __name__=="__main__":
    profile()
    two_sides()
    all_small()
