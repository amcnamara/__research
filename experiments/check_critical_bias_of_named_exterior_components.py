"""Exact rate boxes, independent-component moments, and both signs on the literal 15+15 printer."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, count, product
from math import comb, prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from critical_bias_of_independent_exterior_components import (
    OrientedExterior, bank_cost, bounded_orientation, envelope, honest_flip_banks,
    majority_coefficient, oriented_physical_word, sign_average, threshold_rule, two_rate,
    word_from_banks,
)
from named_affine_couplings_at_opposite_pivot_rows import matching_sections
from small_components_of_the_balanced_exterior import ExteriorComponents


def exact_envelope():
    corners = interior = 0
    quarter = Q(1,4)
    for n in (1,2,3,5,15):
        for low,high in ((Q(0),Q(1)), (Q(1,8),Q(3,8)), (Q(31,128),Q(33,128)),
                         (Q(1,6),Q(4,7))):
            rates = [tuple(sorted((high,)*i+(low,)*(n-i))) for i in range(n+1)]
            profiles = [[bank_cost(a,b)/(2*n) for b in rates] for a in rates]
            for k in range(2*n+1):
                mean = low+(high-low)*Q(k,2*n)
                cap = envelope(low, high, mean, n)
                costs = [profiles[i][k-i] for i in range(max(0,k-n), min(k,n)+1)]
                assert min(costs) == profiles[min(k,n)][max(0,k-n)] >= cap
                if k in (0,n,2*n):
                    assert min(costs) == cap
                corners += len(costs)
            # Compare truly unequal rates at separate positions with the interpolated price.
            rng = Random(551+n)
            for _ in range(16):
                x,y = [[low+(high-low)*Q(rng.randrange(9),8) for i in range(n)] for _ in range(2)]
                val = bank_cost(tuple(x),tuple(y))/(2*n)
                assert val >= envelope(low, high, sum(x+y)/(2*n), n)
                interior += 1
    # Consecutive 12-decimal rational boundaries for the cutoff at both literal error budgets.
    floors = []
    unit = 10**12
    for error in (18,8,0):
        lo,hi = 0,unit//100
        total = quarter-Q(error,2**25)
        while hi-lo > 1:
            mid = (lo+hi)//2
            b = Q(mid,unit)
            price = envelope(quarter-b, quarter+b, total)
            if price > Q(3,32):
                lo = mid
            else:
                hi = mid
        floors.append(lo)
    assert floors == [7865115828, 7868441347, 7871100659]
    return corners, interior, floors


def local_radii():
    threshold_tests = shore_sums = 0
    for m in range(1,12):
        for total in range(-3,4):
            for cutoff in range(-4,5):
                exact = sum(Q(1 if total+sum(word)>cutoff else -1) if total+sum(word)!=cutoff
                            else Q(2,7) for word in product((-1,1), repeat=m)) / 2**m
                assert sign_average(total, m, cutoff, Q(2,7)) == exact
                threshold_tests += 1
        # All sign patterns on the bounded shore occur at separate sites.
        for x in product((-1,1), repeat=m):
            total = sum(abs(sum(a*b for a,b in zip(x,y))) for y in product((-1,1), repeat=m))
            assert Q(total, m*2**m) == majority_coefficient(m)
            shore_sums += 1
            if m >= 8:
                break
    radius = []
    for degree in (114,115,641,642):
        if degree < 200:
            gain,threshold,tie = threshold_rule(degree)
            own = neighbor = Q(0)
            for i in range(degree+1):
                k = 2*i-degree
                g = 1 if k>threshold else (-1 if k<threshold else 1-2*tie)
                mass = Q(comb(degree,i),2**degree)
                own += mass*g
                neighbor += mass*g*k/degree
            assert gain == own*neighbor
        else:
            gain = majority_coefficient(degree)
        per_row = two_rate((1-gain)/4, (1+gain)/4)
        assert (per_row < Q(3,32)) == (degree in (114,641))
        radius.append((degree,float(gain),float(per_row)))
    # Direct threshold marginals, with asymmetric fractional response at the tie layer.
    orientations = 0
    for m in range(1,9):
        _,t,h = threshold_rule(m)
        vals = []
        for own in (-1,1):
            for neighbor in product((-1,1), repeat=m):
                k = own*sum(neighbor)
                g = 1 if k>t else (-1 if k<t else 1-2*h)
                vals.append((own, neighbor, own*g))
        self_part = sum(x*y for x,_,y in vals)/Q(len(vals))
        neighbor_parts = [sum(row[i]*y for _,row,y in vals)/Q(len(vals)) for i in range(m)]
        assert all(self_part*u == threshold_rule(m)[0] for u in neighbor_parts)
        orientations += len(vals)
    return threshold_tests, shore_sums, orientations, radius


def variable_specific_rules():
    rng = Random(726)
    checked = arcs = 0
    for d in (1,2,3):
        outgoing = {v: tuple(((v//d+1)%5)*d+j for j in range(d)) for v in range(5*d)}
        for _ in range(5):
            tables, projections = {}, {}
            for v in outgoing:
                raw = {bits: rng.randrange(-4,5) for bits in product((-1,1),repeat=d+1)}
                table = {bits: Q(t-raw[tuple(-b for b in bits)],8) for bits,t in raw.items()}
                tables[v] = table
                projections[v] = tuple(sum(bits[j]*t for bits,t in table.items())/len(table)
                                       for j in range(d+1))
            actual = Q(1)
            for v, neighbors in outgoing.items():
                for i,u in enumerate(neighbors):
                    left,right = (v,*neighbors),(u,*outgoing[u])
                    names = sorted(set(left)|set(right))
                    assert set(left)&set(right) == {u}
                    total = Q(0)
                    for atom in product((-1,1),repeat=len(names)):
                        x = dict(zip(names,atom))
                        total += tables[v][tuple(x[a] for a in left)]*tables[u][tuple(x[a] for a in right)]
                        checked += 1
                    rho = total/2**len(names)
                    assert rho == projections[v][i+1]*projections[u][0]
                    actual *= abs(rho)
                    arcs += 1
            assert actual <= threshold_rule(d)[0]**(5*d*d)
    return arcs, checked


def variance_transfer():
    """Sum the signed density expansion on overlapping supports, including cancellations."""
    families = [((0,1,2,3),(2,3,4,5),(1,3,5,6)), ((0,2,4,6),(1,2,3,6))]
    measures = products = 0
    for stars in families:
        subsets = {part for star in stars for size in range(1,5) for part in combinations(sorted(star),size)}
        for lam in (Q(1,32),Q(1,8),Q(1,2)):
            for hidden in (0,33,91,127):
                full = moment = square = expanded = Q(0)
                for w in product((0,1), repeat=7):
                    mass = [(1-lam)/2 + lam*int(b==((hidden>>i)&1)) for i,b in enumerate(w)]
                    ratio = [Q(1,2)/x-1 for x in mass]
                    total = sum(min(sum(w[i] for i in star[:2]), sum(w[i] for i in star[2:])) for star in stars)
                    atom = prod(mass)
                    full += Q(total,2**7)
                    moment += atom*total
                    square += atom*total**2
                    expanded += atom*total*sum(prod(ratio[i] for i in part) for part in subsets)
                    products += len(subsets)
                assert full-moment == expanded
                chi = lam**2/(1-lam**2)
                support_square = sum(chi**len(part) for part in subsets)
                assert expanded**2 <= (square-moment**2)*support_square
                assert support_square <= len(stars)*((1-lam)**-4-1)
                measures += 1
    return measures, products


def honest_named_mixtures():
    # A component's single hidden relative word is used consistently at all five of its edges.
    rng = Random(33018)
    products_checked = rows_checked = 0
    full = []
    for half, defects in ((1,0), (1,1), (15,0), (15,1)):
        # In the two-row miniature use a single edge per component to avoid ambiguous degree-two roles.
        length = 1 if half == 1 else 5
        rows = []
        hidden = {p: rng.randrange(2) for p in range(1,length+1)}
        for p in range(1,length+1):
            for c in range(2*half):
                first = length+1+(2 if length==1 else length)*c
                a = first+p-1
                b = first+(p % length) if length > 1 else first+1
                hidden.setdefault(a,rng.randrange(2))
                hidden.setdefault(b,rng.randrange(2))
                positive = (c+p) % (2*half) < half
                truth = hidden[p] ^ int(not positive)
                exception = bool(defects and truth and (c+p)%3 == 0)
                exterior_parity = 1 ^ truth ^ exception
                na = rng.randrange(2)
                nb = na ^ hidden[a] ^ hidden[b] ^ exterior_parity
                rows.append((p if positive else -p, -a if na else a, -b if nb else b))
        assert literal_score(rows,hidden) == 0
        model = ExteriorComponents(rows,half)
        for strength in (Q(0),Q(7872,250000),Q(1,2),Q(1)):
            banks = honest_flip_banks(model,hidden,strength)
            loss,word,mean,rates = word_from_banks(model,banks)
            low,high = (1-strength)/4,(1+strength)/4
            for row,q in rates.items():
                p,a,b = row
                agree = (hidden[abs(a)]^(a<0)) == (hidden[abs(b)]^(b<0))
                assert q == (high if agree else low)
                if hidden[abs(p)] == (p<0):
                    assert q == low
                rows_checked += 1
            upper = len(rows)*two_rate(low, high, half)
            assert loss == literal_score(rows,word) <= mean <= upper
            if not defects:
                assert mean == upper
            if half == 1:
                raw = Q(0)
                for atom in product(*banks.values()):
                    names = {v:(x>>i)&1 for (c,sites),(x,_) in zip(model.sites.items(),atom)
                             for i,v in enumerate(sites)}
                    score = min(literal_score(rows,{**names,1:z}) for z in (0,1))
                    raw += score*prod(prob for _,prob in atom)
                    products_checked += 1
                assert raw == mean
            elif strength == Q(7872,250000):
                assert mean < Q(3*len(rows),32)
                full.append((defects,float(mean/len(rows)),loss))
    return products_checked,rows_checked,full


def planted_tile(degree, n):
    if degree % 2 or n % 2:
        raise ValueError("use even shores for the disjoint rectangles")
    pivots = degree*n
    fresh = count(pivots+1)
    rng = Random(2900+degree*n)
    hubs = [[next(fresh) for _ in range(degree)] for _ in range(30)]
    leaves = [[next(fresh) for _ in range(n)] for _ in range(30)]
    rhs = [[rng.randrange(2) for _ in range(30)] for _ in range(pivots)]
    rectangles = []
    for c in range(0,30,2):
        for a,b in product(range(0,degree,2),range(0,n,2)):
            parts = tuple(((a+i)*n+b+j, c+k) for i,j,k in product((0,1), repeat=3))
            if sum(rhs[p][t] for p,t in parts) % 2 == 0:
                p,t = parts[-1]
                rhs[p][t] ^= 1
            rectangles.append(parts)
    positive = set(range(14)) | {15}
    all_rows, hidden = {}, {}
    for a,b in product(range(degree),range(n)):
        label = a*n+b
        p = label+1
        hidden[p] = rng.randrange(2)
        for c in range(30):
            signed = p if (c-label) % 30 in positive else -p
            parity = 1 ^ rhs[label][c] ^ (signed < 0)
            options = [(i,j) for i,j in product((0,1),repeat=2)
                       if i^j == parity and (i or j or (hidden[p]^(signed < 0)))]
            i,j = rng.choice(options)
            u,v = hubs[c][a],leaves[c][b]
            hidden[u] = hidden[v] = 0
            all_rows[label,c] = (signed, -u if i else u, -v if j else v)
    for rect in rectangles:
        rows = [all_rows[key] for key in rect]
        degrees = Counter(abs(v) for row in rows for v in row)
        assert all(d % 2 == 0 for d in degrees.values())
        assert sum(1 ^ (sum(x < 0 for x in row) % 2) for row in rows) % 2
    rows = tuple(all_rows.values())
    assert literal_score(rows,hidden) == 0 and len(rectangles)*8 == len(rows)
    return rows, hidden, tuple(hubs[c][0] for c in range(4))


def joined_tiles(side, degree=2, n=16):
    rows, hidden, ports = planted_tile(degree, n)
    stride = max(hidden)
    rename = {}
    for i,j in product(range(side),repeat=2):
        a = i*side+j
        for c,b in ((j%2,i*side+(j+1)%side),(2+i%2,((i+1)%side)*side+j)):
            rename[b*stride+ports[c]] = a*stride+ports[c]
    full = []
    for cell in range(side**2):
        for row in rows:
            full.append(tuple((1 if x>0 else -1)*rename.get(cell*stride+abs(x),cell*stride+abs(x)) for x in row))
    return full


def attach_odd_cycles(rows,hidden):
    rows = list(rows)
    fresh = count(max(hidden)+1)
    pivots = [next(fresh) for _ in range(5)]
    for p in pivots:
        hidden[p] = 1
    for c,(_,a,_) in enumerate(rows[:30]):
        sites = [abs(a)]+[next(fresh) for _ in range(4)]
        for v in sites[1:]:
            hidden[v] = 0
        for j,p in enumerate(pivots):
            pivot = p if (c+j)%30 < 15 else -p
            rows.append((pivot, -sites[j], sites[(j+1)%5]))
    assert literal_score(rows,hidden) == 0
    return rows


def literal_controls():
    rng = Random(5162)
    rows,_,_ = planted_tile(4,12)
    permuted,_ = transformed(rows,rng)
    results = []
    for decorated in (False,True):
        micro = [r for part in print_native(rows,decorated)[2] for r in part]
        received,_ = transformed(micro,rng)
        k,word,law = oriented_physical_word(received)
        assert law.mode == "shore" and not matching_sections(law.model)
        assert literal_score(received,word) == k <= law.starting_loss() < Q(3*len(rows),32)
        results.append((len(received),k))
    direct = OrientedExterior(permuted)
    low,high = (1-direct.radius)/4, (1+direct.radius)/4
    for p,a,b in direct.model.rows:
        assert direct.row_probability(a,b,{}) == (low if p>0 else high)
    # Price the actual odd-equation conflicts at the boundary rule with 114 outgoing slots.
    small,h,_ = planted_tile(2,4)
    small = attach_odd_cycles(small,h)
    bound = OrientedExterior(small)
    k,word = bound.word()
    assert bound.mode == "directed" and bound.degree == 114
    assert literal_score(small,word) == k <= bound.starting_loss() < Q(3*len(small),32)
    # Recover the original count on a growing-width cell graph.
    full = joined_tiles(4)
    big = OrientedExterior(full)
    assert nx.is_connected(big.model.interaction) and not matching_sections(big.model)
    z,w = big.word()
    assert literal_score(full,w) == z <= big.starting_loss() < Q(3*len(full),32)
    return len(rows),len(rows)//8,results,(len(small),float(bound.starting_loss()),k),(len(full),z)


def conditional_edges():
    # Enumerate a genuinely nonbipartite component and every conditional read of two roots.
    cycle = nx.cycle_graph(5)
    cycle.add_edge(0,5)
    graph = nx.relabel_nodes(cycle,lambda i:i+1)
    orientation = bounded_orientation(graph,1)
    assert max(Counter(a for a,b in orientation).values()) == 1
    assert bounded_orientation(nx.complete_graph(range(1,6)),1) is None
    # A 2+2 literal star meets four five-cycles. Every component is touched once per pivot.
    rows = []
    for p in range(1,6):
        for c in range(4):
            x,y = 6+5*c+p-1, 6+5*c+(p%5)
            rows.append((p if c < 2 else -p, -x if (p+c)%3 == 1 else x, y))
    law = OrientedExterior(rows,half=2,directed_cap=1)
    checks = 0
    for p,a,b in law.model.rows:
        x,y = abs(a),abs(b)
        involved = sorted({x,y} | {w for v in (x,y) for w,_ in law.out[v]})
        for pinned in combinations(involved,2):
            for fixed in product((-1,1),repeat=2):
                known = dict(zip(pinned,fixed))
                remaining = [v for v in involved if v not in known]
                exact = Q(0)
                for free in product((-1,1),repeat=len(remaining)):
                    roots = {**known, **dict(zip(remaining,free))}
                    mx,my = law.site_mean(x,roots), law.site_mean(y,roots)
                    exact += (1-(mx if a>0 else -mx))*(1-(my if b>0 else -my))/(4*2**len(remaining))
                assert exact == law.row_probability(a,b,known)
                checks += 1
    k,w = law.word()
    assert k == literal_score(rows,w) <= law.starting_loss()
    return checks,k


if __name__ == "__main__":
    print("rate corners, heterogeneous banks, root floors at 10^-12", exact_envelope(), flush=True)
    print("threshold sums, complete sign matrices, oriented projections, 114/115 and 641/642",
          local_radii(), flush=True)
    print("ordered heterogeneous correlations and literal root atoms", variable_specific_rules(), flush=True)
    print("product laws and supported density products", variance_transfer(), flush=True)
    print("complete miniature mixture atoms, honest row rates and 15+15 returned scores",
          honest_named_mixtures(), flush=True)
    print("conditional nonbipartite edges and actual loss", conditional_edges(), flush=True)
    print("ordinary cell, parity defects, recovered physical rows, directed and joined controls",
          literal_controls(), flush=True)
