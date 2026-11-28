"""Check the color-log tail, identical coefficient classes, and the original growing-depth thresholds."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product

from depth_of_a_hidden_physical_sat_bit import (boolean_score, color_tail, depth_for_color_error,
                                               growing_layout, growing_order, sharp_strengths)
from fields_at_a_given_spacer_order import color_series


def log_enclosure(y, terms=12):
    """Positive inverse-hyperbolic-tangent series with a rational upper remainder."""
    t = F(y-1,y+1)
    assert 0 <= t < 1
    odd = t
    partial = F(0)
    for j in range(terms):
        partial += 2*odd/(2*j+1)
        odd *= t*t
    return partial,partial+2*odd/((2*terms+1)*(1-t*t))


def tail_enclosures():
    total = coincident = 0
    for n in range(3,8):
        classes = defaultdict(list)
        for w in product((0,1),repeat=n):
            for probe,demand in ((None,None),(0,n-1)):
                coeff = color_series(w,n,probe=probe,demand=demand)
                for theta in (F(1,96),F(1,511)):
                    weight = sum(x*theta**j for j,x in enumerate(coeff))
                    low,high = log_enclosure(weight/coeff[0])
                    for degree in (0,1,3,5):
                        z0,exponent = boolean_score(w,theta,degree,probe=probe,demand=demand)
                        tail = color_tail(n,theta,degree)
                        assert z0 == coeff[0] and exponent-tail <= low <= high <= exponent+tail
                        assert depth_for_color_error(n,theta,tail) == degree
                        if degree in (1,3):
                            classes[probe,demand,theta,tuple(coeff[:degree+1]),degree].append((low,high))
                        total += 1
        for (_,_,theta,_,degree),intervals in classes.items():
            if len(intervals) > 1:
                assert max(h for _,h in intervals)-min(l for l,_ in intervals) <= 2*color_tail(n,theta,degree)
                coincident += len(intervals)
    return total,coincident


def exact_decision_degree():
    records = []
    for order in (1,2,3,5,8,12,20):
        c = sharp_strengths(order,F(1,8),8)
        m = 8
        n = m*c['rows_per_clause']
        assert color_tail(n,c['theta'],order) > 128*m
        assert color_tail(n,c['theta'],order+1) <= m
        depth = depth_for_color_error(n,c['theta'],m)
        assert depth == order+1
        records.append((order,c['coupling'],n.bit_length(),depth,
                        c['tail_per_clause'].denominator.bit_length()-c['tail_per_clause'].numerator.bit_length()))
    return records


def growing():
    records = []
    for power in (3,20,80,256,768,2048,4096):
        m = 1 << power
        order = growing_order(m)
        c = sharp_strengths(order,F(1,8),8)
        ell = order+1
        assert (ell == 2 or ell*ell*(1+(power+1).bit_length()) <= power+1)
        n = m*c['rows_per_clause']
        assert color_tail(n,c['theta'],ell) <= m
        records.append((power,order,c['coupling'],n.bit_length()))
    yes = [(1,2,3)]*8
    no = [tuple(s*j for j,s in enumerate(signs,1)) for signs in product((-1,1),repeat=3)]
    layouts = [growing_layout(rows,F(1,8),8)[0] for rows in (yes,no)]
    a,b = layouts
    assert (a.distance,a.demand_after,a.ring.total,a.code.sizes) == (b.distance,b.demand_after,b.ring.total,b.code.sizes)
    for L in layouts:
        assert L.code.cut.bonus == 1
        for term in (0,2,5,len(L.code.cut.edges)-1):
            assert L.term_sign(term,L.row) == L.code.cut.edges[term][2]
    return records


if __name__ == '__main__':
    print("rational pointwise color tails and equal-coefficient pairs grouped by value",tail_enclosures(),flush=True)
    print("retained degrees, coupling, budget row bits, sufficient degree, tail saving bits",exact_decision_degree(),flush=True)
    print("log clause counts, retained degrees, coupling and row budget bits",growing(),flush=True)
