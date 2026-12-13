"""Read the quotient in first-class slot order with no vertex or circuit labels."""

from fractions import Fraction as F

from check_both_absent_prism_colors_against_independent_set_thresholds import exact
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin
from two_route_marker_odds_without_counting_prism_completions import marker_bounds,signed_coin
from unit_independent_sets_with_a_both_absent_prism_marker import calibrated_contacts,unit_contacts


def recover(program):
    n = program.m
    triples = []
    for i in range(n):
        j = program.successor[i]
        h = program.successor[j]
        assert n<=j<2*n<=h<3*n and program.successor[h]==i
        triples.append((i//3,(j-n)//3,(h-2*n)//3))
    return triples,int(not program.inverted)


def test(d,wheel):
    n,k,s = 6,3,16
    graph = [(i,(i+1)%5) for i in range(5)]
    if wheel:
        graph.extend((i,5) for i in range(5))
    edges = calibrated_contacts(n,graph,k,s,d)
    a = unit_contacts(edges).program
    actual,mark = recover(a)
    try:
        RoutedLatin(actual,mark)
    except ValueError as err:
        assert "no pendant or twin" in str(err)
    else:
        raise AssertionError("exact pruning already succeeds")
    report = marker_bounds(actual,mark)
    assert report.kind=="00" and report.degree==(d,d)
    # Only the calibrated inequality on q is used by signed_coin. Supply
    # its rigorous dyadic upper bound; this does not alter the returned law.
    N = 38*(2*((3+27*a.m+5)//6))
    q_bound = F(1,1<<(7*(2*N+31)))
    toss = signed_coin(report,a.inverted,N,q_bound)
    counts,p,yes = exact(n,graph,k,s,d)
    assert yes!=wheel and a.inverted
    margin = abs(toss.probability()-(1-p))
    assert (margin>F(1,4)+F(1,128))==(d==4)
    if d==3:
        assert margin<=toss.error<F(1,4)
    print("d, wheel, cells, N, XOR, earlier coin, TV at floor",d,wheel,len(edges),N,
          *[round(float(x),10) for x in (1-p,toss.probability(),margin)],flush=True)
    return a.m,p,toss.probability()


if __name__=="__main__":
    for d in (3,4):
        n,p,a = test(d,False)
        m,q,b = test(d,True)
        assert n==m and a==b and (q-p>F(1,2)+F(1,40))==(d==4)
