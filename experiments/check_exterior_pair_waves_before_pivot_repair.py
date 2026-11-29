"""Exact threshold enclosures, literal signed neighborhoods and complete native words."""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_gaussian_witnesses_on_signed_ordinary_triples import asin_small, atan_small, sqrt_bounds
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from exterior_pair_waves_before_pivot_repair import (
    ExteriorPairWave, chosen_radius, critical_correlation, discover_pivots, ghost_weights,
    inner, integer_shell, passing_printed, radial_certificate, role_rows,
)
from high_girth_tables_for_balanced_pivot_sources import optimal_word


def endpoints():
    a, b = atan_small(F(1,5)), atan_small(F(1,239))
    pi_lo, pi_hi = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    outputs = []
    for degree, radius in ((890378,None),(890379,None),(890378,4096),(890378,8192)):
        if radius is None:
            low, high = sqrt_bounds(degree)
            angle_lo, angle_hi = asin_small(1/high)[0], asin_small(1/low)[1]
        else:
            gamma = radial_certificate(degree,radius)
            angle_lo, angle_hi = (x/2 for x in asin_small(gamma))
        p_lo = F(1,4)-angle_hi/pi_lo
        p_hi = F(1,4)-angle_lo/pi_hi
        scale = 10**18
        p_lo = F((p_lo*scale).__floor__(),scale)
        p_hi = F((p_hi*scale).__ceil__(),scale)
        # Compute the cost as the sum of squared upper tails of one binomial.
        def tail_price(p):
            weights = [comb(15,j)*p**j*(1-p)**(15-j) for j in range(16)]
            return sum(sum(weights[j:])**2 for j in range(1,16))/30
        costs = [tail_price(p) for p in (p_lo,p_hi)]
        assert costs == [common_price(15,p) for p in (p_lo,p_hi)]
        floors = [((v-F(3,32))*10**13).__floor__() for v in costs]
        assert floors[0] == floors[1]
        outputs.append(floors[0])
    assert outputs == [-202,663,257,-87]
    low, high = critical_correlation()
    root_lo = F(249662663805308096655,10**21)
    root_hi = root_lo + F(1,10**21)
    assert common_price(15,root_lo) < F(3,32) < common_price(15,root_hi)
    def sine(x,terms):
        return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(terms))
    assert low < sine(2*pi_lo*(F(1,4)-root_hi),4)
    assert high > sine(2*pi_hi*(F(1,4)-root_lo),5)
    assert low**2 > F(4*(890379-1),890379**2)
    # Uniformly allow the dyadic square-root approximation at every smaller cap.
    lower_factor = (1-F(1,2**76)) * (1-F(5,8193**2+1))
    assert lower_factor**2*F(4*890377,890378**2) > high**2
    assert chosen_radius(890378) == 8192 and chosen_radius(890379) is None
    assert chosen_radius(222594) == 1 and chosen_radius(222595) != 1
    assert chosen_radius(580852) == 4 and chosen_radius(785105) == 8
    precision = 10**23
    target = common_price(15,F(1,4))-F(77,2**25)
    frontier = []
    for d in (4011054095,4011054096):
        root_lo,root_hi = sqrt_bounds(d)
        lo = F(1,4)-asin_small(1/root_lo)[1]/pi_lo
        hi = F(1,4)-asin_small(1/root_hi)[0]/pi_hi
        lo = F((lo*precision).__floor__(),precision)
        hi = F((hi*precision).__ceil__(),precision)
        bounds = [((common_price(15,p)-target)*10**20).__floor__() for p in (lo,hi)]
        assert bounds[0] == bounds[1]
        frontier.append(bounds[0])
    assert frontier == [-24942,3663]
    p = F(1,4)
    mass = [comb(15,j)*p**j*(1-p)**(15-j) for j in range(16)]
    derivative = sum(sum(mass[j:])*comb(14,j-1)*p**(j-1)*(1-p)**(15-j)
                     for j in range(1,16))
    assert derivative == F(16450166124840233,36028797018963968)
    return outputs,frontier


def shell_checks():
    comparisons = 0
    for degree,radius in product((2,3,4,7,32,109,222594,890378),(1,2,4,6,8,16,32)):
        coefficients = integer_shell(degree,radius)
        counts = [1]+[degree*(degree-1)**(j-1) for j in range(1,radius+1)]
        norm = sum(n*c*c for n,c in zip(counts,coefficients))
        neighbors = sum(counts[j]*coefficients[j]*coefficients[j-1] for j in range(1,radius+1))
        assert F(2*neighbors,degree*norm) == radial_certificate(degree,radius)
        comparisons += 1
    ghost_count = 0
    for degree in (2,3,4,7,32,109,222594,890378):
        for deficit in sorted({0,1,degree//2,degree-1,degree}):
            for depth in (1,2,3,4,11,24):
                weights = ghost_weights(degree,deficit,depth)
                assert sum(w*w for w in weights) == deficit*(degree-1)**(depth-1)
                assert len(weights) <= 3*(degree*degree).bit_length()
                ghost_count += 1
    return comparisons,ghost_count


def layered_paths(length):
    """A pivot per path edge, with a disjoint exterior path in each of its 30 rows."""
    rows = []
    for i in range(length):
        pivot = 30*(length+1)+i+1
        for j in range(30):
            u = j*(length+1)+i+1
            a = -u if (i+3*j)%5 < 2 else u
            b = -(u+1) if (4*i+j)%7 < 3 else u+1
            rows.append((pivot if j<15 else -pivot,a,b))
    return rows


def literal_padding(rows, degree, radius):
    """Build every ghost vertex separately, then take signed balls in that graph."""
    graph = defaultdict(dict)
    for _,a,b in rows:
        u,v = abs(a),abs(b)
        graph[u][v] = graph[v][u] = 1 if (a<0)!=(b<0) else -1
    roots = tuple(graph)
    fresh = max(roots)+1
    for root in roots:
        frontier = [root]
        for h in range(radius):
            new = []
            for v in frontier:
                for _ in range(degree-len(graph[v])):
                    graph[v][fresh] = graph[fresh][v] = 1
                    new.append(fresh)
                    fresh += 1
            frontier = new
    shell = integer_shell(degree,radius)
    def one(root):
        queue = deque([(root,0,1)])
        result = {}
        while queue:
            v,j,s = queue.popleft()
            if v in result:
                continue
            result[v] = s*shell[j]
            if j<radius:
                queue.extend((w,j+1,s*t) for w,t in graph[v].items() if w not in result)
        return result
    return {v:one(v) for v in roots}


def gram_and_word_controls(rng):
    pair_checks = word_checks = 0
    for degree,radius in ((2,1),(2,4),(3,2),(4,4)):
        rows = layered_paths(5)
        model = ExteriorPairWave(rows,degree=degree,radius=radius)
        direct = literal_padding(rows,degree,radius)
        for group in model.groups.values():
            names = [abs(v) for row in group for v in row[1:]]
            for i,u in enumerate(names):
                for v in names[:i+1]:
                    expected = inner(direct[u],direct[v])
                    assert inner(model.labels[u],model.labels[v]) == expected
                    assert inner(model.forms[u],model.forms[v]) == expected
                    pair_checks += 1
        for _ in range(8):
            direction = [rng.randrange(-30,31) for _ in range(model.color_count)]
            exterior = {v:int(sum(direction[j]*a for j,a in f.items())<0)
                        for v,f in model.forms.items()}
            word = optimal_word(model.rows,exterior)
            for group in model.groups.values():
                v = abs(group[0][0])
                assert literal_score(group,word) == min(
                    literal_score(group,word|{v:bit}) for bit in (0,1))
                word_checks += 2*len(group)
        actual = model.passing_word()
        assert 32*literal_score(rows,actual)<3*len(rows)
    return pair_checks,word_checks


def hub_rows(degree):
    """Thirty K_(2,degree) exterior layers, joined by sharing each pivot across layers."""
    rows = []
    for h,i in product(range(2),range(degree)):
        pivot = 30*(degree+2)+h*degree+i+1
        for j in range(30):
            u,v = j*(degree+2)+h+1,j*(degree+2)+i+3
            code = (0,3,1,2)[((j%15 + i*i+7*h+3*h*i)%15)%4]
            rows.append((pivot if j<15 else -pivot,-u if code&1 else u,-v if code&2 else v))
    return rows


def hub_and_print_controls(rng):
    reports = []
    physical = 0
    for degree in (5,109):
        rows = hub_rows(degree)
        pivots = {abs(p) for p,_,_ in rows}
        ext = {abs(v) for row in rows for v in row[1:]}
        assert discover_pivots(rows) == pivots
        for bit in (0,1):
            word = optimal_word(rows,dict.fromkeys(ext,bit))
            assert literal_score(rows,word) == 4*len(pivots)
        # Some old signs conflict around a four-cycle in an exterior layer.
        edge = {(abs(a),abs(b)): (-1 if (a<0)==(b<0) else 1) for _,a,b in rows}
        assert any(edge[j*(degree+2)+1,j*(degree+2)+i+3] *
                   edge[j*(degree+2)+2,j*(degree+2)+i+3] *
                   edge[j*(degree+2)+1,j*(degree+2)+ii+3] *
                   edge[j*(degree+2)+2,j*(degree+2)+ii+3] < 0
                   for j in range(30) for i,ii in combinations(range(degree),2))
        model = ExteriorPairWave(rows)
        assert model.degree == degree and model.radius == 1
        result = model.passing_word()
        old = literal_score(rows,result)
        assert 32*old < 3*len(rows)
        scores = []
        for decorated in (False,True):
            _,_,blocks = print_native(rows,decorated)
            changed,changes = transformed([r for group in blocks for r in group],rng)
            # Exercise both the automatically recovered shore and the optional received names.
            names = [abs(changes[v]) for v in pivots] if decorated else None
            word,score = passing_printed(changed,names)
            assert set(word) == {abs(v) for row in changed for v in row}
            assert literal_score(changed,word) == score and 32*score < 3*len(rows)
            physical += len(changed)
            scores.append(score)
        reports.append((degree,len(rows),model.color_count,old,*scores))
    return reports,physical


def role_controls():
    forced = layered_paths(3)
    assert len(discover_pivots(forced)) == 3
    binary = []
    ambiguous = []
    for i,j in product(range(30),repeat=2):
        a = i+1 if j<15 else -(i+1)
        b = 31+(i+j)%30
        b = b if j<15 else -b
        binary.append((a,b,61+30*i+j))
        c = 61+j if i<15 else -(61+j)
        ambiguous.append((a,b,c))
    chosen = discover_pivots(binary)
    assert chosen in (set(range(1,31)),set(range(31,61)))
    grouped = role_rows(binary)
    assert set(grouped) == chosen and all(len(star)==30 for star in grouped.values())
    assert discover_pivots(ambiguous) is None
    assert set(role_rows(ambiguous,set(range(1,31)))) == set(range(1,31))
    return len(forced)+len(binary)+len(ambiguous)


def rejected_dependence():
    rows = [(1000 if i<15 else -1000,2*i+1,2*i+2) for i in range(30)]
    rows += [(1001,1,3)]
    rows += [(1001 if i<15 else -1001,70+2*i,71+2*i) for i in range(1,30)]
    try:
        ExteriorPairWave(rows,degree=2,radius=1)
    except ValueError as error:
        assert "dependent" in str(error)
    else:
        raise AssertionError("shared noise between critical pairs was accepted")
    return 1


if __name__ == "__main__":
    rng = Random(13050791)
    print("Threshold floors in 10^-13 and near-extremal floors in 10^-20",endpoints(),flush=True)
    print("Radial dot products and compressed ghost multiplicities",shell_checks(),flush=True)
    print("Literal/colored covariance comparisons and conditional row scores",
          gram_and_word_controls(rng),flush=True)
    print("Shore recognition rows and rejected dependent arrangement",
          role_controls(),rejected_dependence(),flush=True)
    print("Exterior degree, rows, colors, old/bare/decorated losses and microscopic rows",
          hub_and_print_controls(rng),flush=True)
