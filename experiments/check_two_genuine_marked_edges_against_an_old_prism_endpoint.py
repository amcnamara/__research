"""Compare the old endpoint, the new edge and independently counted original fillings."""

from fractions import Fraction as F
from random import Random

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import (
    comparison as old_comparison, recover, schedule,
)
from check_opposed_centers_on_growing_prism_graphs import observed_layers
from conditioned_cyclic_planar_sat_spin_words import edge_options
from one_edge_in_both_degree_six_prism_shores import (
    HIGH, LOW, MID, RADIUS, comparison, endpoint_type, low_marker, pair_draw, two_layers,
)
from parity_of_correlated_occupations_on_a_numbered_prism import MarkedShore, affine_mark
from shores_of_measured_implications_with_a_bipartite_count_oracle import BipartiteCountShore
from two_unmeasured_sat_names_in_a_parsimonious_prism import ThreeFillShore


def independent(g):
    return sum(all(not(t>>i&t>>j&1) for i,j in g.edges()) for t in range(1<<len(g)))


def localize(law,old,rows):
    """Discard constant slots on this shore before constructing the finite contraction graph."""
    changes=baseline=0
    for j,(u,v) in enumerate(law.ends):
        a,b,c=edge_options(0,(old>>u)&1,(old>>v)&1,(0,)*12)[1][0]
        changes|=((a^b)|(a^c))<<(law.n+12*j)
        baseline|=a<<(law.n+12*j)
    return tuple((None,m&changes,r^((m&~changes&baseline).bit_count()%2)) for _,m,r in rows)


def check_job(g,r,j,extra=False):
    Z=independent(g)
    job=comparison(g,r,j)
    prior=old_comparison(g,r,j,bounded=False,allow_nonbipartite=True)
    counts=Z**r,2**j
    for use_edge in (False,True):
        item=job if use_edge else prior.job
        rate=3*1088*job.common if use_edge else prior.base
        law,olds,rows=observed_layers(item)
        for index,old in enumerate(olds):
            sh=MarkedShore(law,old,rows)
            if use_edge:
                sites=sum(1<<v for v in job.taps)
                marks,constant=affine_mark(sh,sites,0)
                assert constant==0 and endpoint_type(sh.graph,marks)==(HIGH,LOW)[index]
            else:
                marks,constant=affine_mark(sh,1<<item.probe[0],item.probe[1])
                assert not marks and constant==1-index
            try:
                BipartiteCountShore(law,old,rows)
            except ValueError as e:
                assert index==0 and not nx.is_bipartite(g) and "implication gauge" in str(e)
            else:
                assert index==1 or nx.is_bipartite(g)
            # Count all residual roots using only the connected components of the actual graph.
            number=sh.constant
            for c in nx.connected_components(sh.graph):
                number*=independent(nx.convert_node_labels_to_integers(sh.graph.subgraph(c)))
            assert number==rate*counts[index]
            if extra:
                assert ThreeFillShore(law,old,localize(law,old,rows)).count==number
    return counts


def common_extremes():
    # Equal extremes, an interior edge, and shared leaves giving the same low endpoint.
    high=nx.path_graph(2)
    low=low_marker()
    common=nx.Graph([(0,1)]+[(u,v) for u in (0,1) for v in range(2,7)])
    for g in (high,low,common,nx.complete_graph(7)):
        job=two_layers(g,g)
        law,old,rows=observed_layers(job)
        for o in old:
            s=MarkedShore(law,o,rows)
            marks,c=affine_mark(s,sum(1<<v for v in job.taps),0)
            assert c==0
            expected=HIGH if g is high else None if len(g.edges())==21 else LOW
            assert endpoint_type(s.graph,marks)==expected
    print("eight unanimous and interior classifications passed")


def counter():
    total=0
    for n in range(1,10):
        slack=RADIUS-F(1,4)
        rel=F(1,3)
        b,r,trials=schedule(n,rel,F(1,10),slack)
        assert 2**b*slack>=4
        for Z in range(1,2**n+1):
            front=Z**r
            # The expected return is decreasing in j. Check the two closest separated thresholds.
            high=front.bit_length()-1-b
            low=(front-1).bit_length()+b
            for j in (high,low):
                if not 1<=j<=n*r:
                    continue
                back=1<<j
                p=(front*HIGH+back*LOW)/(front+back)
                if j==high:
                    assert front>=back<<b and p-F(1,4)-slack/4>=MID+slack/2
                else:
                    assert back>=front<<b and p+F(1,4)+slack/4<=MID-slack/2
            def answer(j,maximize):
                return j<=high or (maximize and j<low)
            for flag in (False,True):
                # These two monotone extremes enclose arbitrary replies inside the band.
                out=recover(n,r,lambda j:answer(j,flag))
                assert abs(out/Z-1)<rel
                total+=1
    rng=Random(87431)
    for p in (LOW,MID,HIGH):
        D=1<<70
        bits=D.bit_length()+7
        threshold=int(p*(1<<bits))
        assert 0<=p-F(threshold,1<<bits)<F(1,256*D)
        u,v=pair_draw(p,D,rng)
        assert {u,v}<={0,1}
    print("adversarial threshold extremals",total,"quarter slack",slack,"b,r,m",b,r,trials)


def run():
    for g in (nx.complete_graph(3),nx.complete_graph(7)):
        try:
            old_comparison(g,1,1,bounded=False)
        except ValueError as err:
            assert "bipartite" in str(err)
        else:
            raise AssertionError("changed legacy default")
    tested=0
    for g in nx.graph_atlas_g():
        if 1<=len(g)<=5:
            for j in {1,len(g)}:
                check_job(g,1,j,extra=True)
                tested+=1
    for g in (nx.complete_graph(7),nx.complete_bipartite_graph(6,6),
              nx.disjoint_union_all([nx.empty_graph(2),nx.cycle_graph(3)])):
        for j in (1,2*len(g)):
            print("two copies",g,j,check_job(g,2,j))
            tested+=1
    print("old and new comparisons",tested)
    common_extremes()
    counter()


if __name__=="__main__":
    run()
