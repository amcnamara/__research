"""Price connected calibrated counts and the interaction lost by disconnecting the marked path."""

from fractions import Fraction as F
from itertools import product

import networkx as nx

from check_one_edge_in_both_degree_six_prism_shores import logical_bins
from check_opposed_centers_on_growing_prism_graphs import observed_layers
from check_two_genuine_marked_edges_against_an_old_prism_endpoint import localize
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    BAND, HIGH, LOW, MID, SLACK, calibration, calibration_count, counts, forecast, invert,
    path_value, rooted_graph, two_layers,
)
from parity_of_correlated_occupations_on_a_numbered_prism import MarkedShore, affine_mark
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def connected_controls():
    assert SLACK==F(11,560) and F(1,1<<BAND)<SLACK/4
    for leaves in (0,5):
        for blocked in (0,1):
            total,odd=counts(5,leaves,blocked)
            if leaves:
                assert F(odd,total)>HIGH
            else:
                assert F(odd,total)<=LOW
            print("leaves, blocked, rate",leaves,blocked,F(odd,total))
    for extra,j in product((0,1),(0,80,99)):
        first=rooted_graph(nx.cycle_graph(3),0,2,extra)
        second=calibration(j)
        job=two_layers(first,second)
        law,olds,rows=observed_layers(job)
        total=ones=0
        for index,old in enumerate(olds):
            sh=MarkedShore(law,old,rows)
            marks,c=affine_mark(sh,sum(1<<v for v in job.taps),0)
            assert len(marks)==2 and c==0
            assert nx.is_connected(sh.graph) and nx.is_isomorphic(sh.graph,(first,second)[index])
            assert sh.constant==job.common
            ball=set(marks).union(*(sh.graph[x] for x in marks))
            assert nx.is_isomorphic(sh.graph.subgraph(ball),calibration(0))
            clipped=localize(law,old,rows)
            check=ThreeFillShore(law,old,clipped)
            assert check.width<=2
            y,z=logical_bins(law,old,clipped,sum(1<<v for v in job.taps),0)
            expected=[calibration_count(j,odd=o) if index else forecast(2,4,3,extra,odd=o)
                      for o in (False,True)]
            assert (y+z,z)==tuple(job.common*w for w in expected)
            assert check.count==y+z
            total+=y+z
            ones+=z
        print("measured logical",extra,j,job.common,F(ones,total))
        if j==0:
            assert F(ones,total)-F(1,4)-F(1,4000)>MID
        if j==99:
            assert F(ones,total)+F(1,4)+F(1,4000)<MID


def paths():
    checks=0
    for n in range(1,11):
        for weight in (F(1,4),F(1,3),F(1,2),F(2,3),F(1)):
            for leaves in (0,1,5):
                values=[F(0)]*3
                for w in range(1<<n):
                    if w & (w>>1):
                        continue
                    k=w.bit_count()
                    mass=counts(5,leaves,w&1)[0]*weight**k
                    for m in range(3):
                        values[m]+=mass*k**m
                Z,S,T=values
                assert Z==path_value(n,weight,5,leaves)
                if n>=2:
                    assert (T*Z-S*S)/Z**2>=F(n,75)
                checks+=1
    print("rational variance and count checks",checks)
    # The nominal partition can be exponentially wrong if the path contacts are severed.
    r=64
    disconnected=4**r*path_value(r,1)
    connected=forecast(r,4,3,0)
    assert disconnected>50*connected
    print("two triangle masses, detached distortion",forecast(2,4,3,0,1,1),
          forecast(2,4,3,1,1,1),float(disconnected/connected))


def count_checks():
    exact=adverse=0
    for z in range(2,26):
        r=z*2
        n=z.bit_length()
        for w in range((z+1)//2,z+1):
            both=[int(forecast(r,z,w,k)) for k in (0,1)]
            assert invert(n,r,*both)==(F(w,z),F(z))
            exact+=1
    for z,w in ((2,1),(4,3),(65,64),(127,64)):
        for r in (64,192):
            values=[int(forecast(r,z,w,k)) for k in (0,1)]
            def extremes(value):
                prev=now=0
                j=0
                while True:
                    v=calibration_count(j)
                    if value>=v<<BAND:
                        prev=v
                    if v>=value<<BAND:
                        return prev,now
                    now=v
                    j+=1
            for x,y in product(*(extremes(v) for v in values)):
                t,result=invert(z.bit_length(),r,x,y)
                assert F(1,2)<=t<=1
                assert (result+F(1,r))**r * 2**5120 >= z**r
                assert result**r<=z**r*2**8192
                assert abs(result/z-1)<F(1,2)
                adverse+=1
    print("exact ratio reconstructions, hostile thresholds",exact,adverse)


if __name__=="__main__":
    connected_controls()
    paths()
    count_checks()
