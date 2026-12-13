"""Check the projected counts, calibration and signed physical tap convention."""

from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from linear_positive_triples_on_a_programmable_prism import linear
from rotations_of_two_routed_colors_at_ranked_prism_joins import RoutedLatin, RotationFactors
from shared_color_completions_at_the_prism_marker import SharedColorTable
from two_route_marker_odds_without_counting_prism_completions import marker_bounds
from unit_independent_sets_with_a_both_absent_prism_marker import (
    calibrated_contacts, favored_neighbors, masses, unit_contacts)


def check_ports(job):
    table = RotationFactors(job.triples,0)
    assert set(table.weights.values())=={(1,1)} and table.scalar==1
    image = {}
    for i,(x,y) in enumerate(job.contacts):
        for k,vertex in enumerate((x,y),1):
            g = table.group[3*i+k]
            assert image.setdefault(vertex,g)==g
    assert len(set(image.values()))==len(image)==table.circuits
    assert [set(a) for a in table.edges]==[{image[x],image[y]} for x,y in job.contacts]


def ring_endpoints():
    for d in (1,2,3,4):
        profiles = []
        for inv in (True,False):
            for j,e in enumerate(favored_neighbors(d)):
                job = unit_contacts(e,inverted=inv)
                check_ports(job)
                a = job.program
                assert linear(a.circuit().clauses) and a.marker==(1 if inv else 4)
                assert job.split.decode(a.default)==sum(1<<i for i in job.default)
                prior = RoutedLatin(job.triples,0)
                raw = SharedColorTable(job.triples,0)
                assert raw.counts()==prior.counts()==(2,1<<(j*d))
                out = marker_bounds(job.triples,0)
                assert out.degree==(j*d,j*d)
                profiles.append((a,raw.peak))
        assert profiles[0][0].default==profiles[1][0].default
        print("neighbors, contacts, peak, membership",d,len(e),max(w for _,w in profiles),
              F(1,3),F(1<<d,2+(1<<d)),flush=True)


def poly(n,edges):
    result = [0]*(n+1)
    for mask in range(1<<n):
        if all(not (mask>>i&1 and mask>>j&1) for i,j in edges):
            result[mask.bit_count()] += 1
    return result


def exact(n,edges,k,s,d):
    p = poly(n,edges)
    nonempty = sum(c*((1<<s)-1)**i for i,c in enumerate(p) if i)
    total = masses(nonempty,1<<((2*k-1)*s//2),d)
    return total,F(total[1],sum(total)),any(p[k:])


def matched(n,edges,k,s,d,inverted):
    c = calibrated_contacts(n,edges,k,s,d)
    job = unit_contacts(c,inverted=inverted)
    assert len(c)==1+(d*(2+n*s) if d else 2*n*s)+(s*(2*k-1)//2)*n*s+comb(n,2)*s*s
    check_ports(job)
    counts,p,_ = exact(n,edges,k,s,d)
    old = marker_bounds(job.triples,0)
    assert old.kind=="00" and old.degree==(d or n*s,)*2
    assert old.refined[0]<=p<=old.refined[1]
    try:
        engine = RoutedLatin(job.triples,0)
    except ValueError as e:
        assert "no pendant or twin" in str(e)
        return False
    assert engine.counts()==counts
    for b in (0,1):
        choice = engine.draw(Random(341+b),bit=b)
        assert (0 in choice)==b and engine.verify(choice)
    return True


def calibration():
    covered = declined = 0
    for n in range(1,5):
        pairs = tuple(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            edges = [e for i,e in enumerate(pairs) if mask>>i&1]
            for d in (0,3,4):
                if matched(n,edges,min(n,2),4,d,bool(mask%2)):
                    covered += 1
                else:
                    declined += 1
    cycle = [(j,(j+1)%5) for j in range(5)]
    for d in (0,3,4):
        assert not matched(5,cycle,3,4,d,True)
    print("small acquired, refused, further C5 refusals",covered,declined,3,flush=True)
    for d in (0,3,4):
        p = []
        for e in ([],[(0,1)]):
            assert matched(2,e,2,12,d,True)
            counts,v,_ = exact(2,e,2,12,d)
            p.append(v)
            print("neighbors, support-edge, counts, membership",d,len(e),counts,v,flush=True)
        assert (abs(p[0]-p[1])>F(1,2)+F(1,256))==(d!=3)

    # These are direct graph-level bounds. No large microscopic stream is created.
    compared = 0
    for n in range(1,10):
        examples = ([],list(combinations(range(n),2)),
                    [(i,i+1) for i in range(n-1)],[(0,i) for i in range(1,n)])
        for edges in examples:
            for k in range(1,n+1):
                for d in (0,1,2,3,4,8):
                    s = 2*(n+d+12)
                    counts,p,yes = exact(n,edges,k,s,d)
                    limit = (F(1,3) if yes else F(1<<d,2+(1<<d))) if d else (1 if yes else F(1,3))
                    assert abs(limit-p)<F(1,1<<10)
                    if d==0 or d>=4:
                        mid = (F(1,3)+F(1<<d,2+(1<<d)))/2 if d else F(2,3)
                        assert (p>mid)==(yes if not d else not yes)
                        assert abs(mid-p)>F(1,4)+F(1,40)
                    compared += 1
    print("powered membership tests",compared,flush=True)


if __name__=="__main__":
    ring_endpoints()
    calibration()
