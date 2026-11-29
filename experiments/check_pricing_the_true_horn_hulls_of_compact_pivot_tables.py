"""Independent meet enumeration, true named optima, and the mixed charged-loss inequality."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

from check_local_word_lists_at_balanced_pivots import forbidden_corner
from check_one_sided_pivot_costs import parity_packets
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_switching_the_total_loss_of_pivot_tables import make_rows
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_unequal_pivot_stars_from_folded_queries import flip_masks, fold
from high_girth_tables_for_balanced_pivot_sources import lift_table, ordinary_rows, powered_slots, smooth_sections
from pricing_the_true_horn_hulls_of_compact_pivot_tables import (
    OrientedHull, conditional_gauge, mask_of, native_priced_horn_word, priced_horn_word,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def exact_hulls():
    compared = certificates = 0
    for relation in range(256):
        costs = [0 if (relation >> i)&1 else i%3+1 for i in range(8)]
        for gauge in range(8):
            h = OrientedHull(costs, gauge)
            reachable = {i ^ gauge for i,v in enumerate(costs) if not v}
            while True:
                expanded = reachable | {i & j for i in reachable for j in reachable}
                if expanded == reachable:
                    break
                reachable = expanded
            assert h.worst == max((costs[a^gauge] for a in reachable), default=0)
            for a in range(8):
                assert (h.common[a] == a) == (a in reachable)
                if a in reachable:
                    words = h.witnesses(a^gauge)
                    assert 1 <= len(words) <= 4 and all(not costs[w] for w in words)
                    mask = 7
                    for w in words:
                        mask &= w ^ gauge
                    assert mask == a
                    certificates += 1
                compared += 1
    return compared, certificates


def active_characterization():
    rng = Random(91417)
    judged = drifts = 0
    for trial in range(48):
        n = rng.randint(3,5)
        pairs = rng.sample(list(combinations(range(n),2)), min(n+1,n*(n-1)//2))
        masks = []
        signs = [rng.randrange(4) for _ in pairs]
        for x in range(1 << n):
            masks.append(mask_of(((x>>u)&1) == (s&1) and ((x>>v)&1) == (s>>1)
                                 for (u,v),s in zip(pairs,signs)))
        size = 1 << len(pairs)
        costs = [min((m & b).bit_count() for m in masks) for b in range(size)]
        # Original bits are active-edge indicators. At the oriented zero word the
        # edges marked one in the gauge are the heads, active when the oriented bit is zero.
        for gauge in rng.sample(range(size), min(12,size)):
            hull = OrientedHull(costs, gauge)
            for a in range(size):
                body, heads = a & ~gauge, a & gauge
                allowable = [m for m in masks if not (m & body)]
                ok = bool(allowable) and all(any(not (m >> j)&1 for m in allowable)
                                             for j in range(len(pairs)) if (heads >> j)&1)
                assert ok == (hull.common[a^gauge] == (a^gauge))
                judged += 1
        # Conditional expectation of the actual local envelope charges.
        tables = {}
        for c in range(5):
            sites = tuple(sorted(rng.sample(range(1,7),3)))
            values = [rng.randrange(3) for a in range(8)]
            values[rng.randrange(8)] = 0
            tables[c] = (sites, values)
        found = conditional_gauge(tables, set(range(1,7)))
        score = sum(OrientedHull(v, mask_of(found[p] for p in s)).worst for s,v in tables.values())
        total = sum(OrientedHull(v,g).worst for _,v in tables.values() for g in range(8))
        assert 8*score <= total
        drifts += 1
    return judged, drifts


def multiple_meets():
    records = []
    for k in range(2,7):
        groups = [(2*i+1,2*i+2) for i in range(k)]
        body = [(-a,-b) for i,j in combinations(range(k),2) for a in groups[i] for b in groups[j]]
        fillings = []
        lowest = len(body)+k
        for bits in product((0,1), repeat=2*k):
            word = dict(enumerate(bits,1))
            cost = literal_score(body,word)
            heads = mask_of(not literal_score([row],word) for row in groups)
            lowest = min(lowest,cost+k-heads.bit_count())
            if not cost:
                fillings.append(heads)
        assert lowest == k-1
        assert set(fillings) == {0} | {1 << j for j in range(k)}
        named_bits = 0
        if k == 3:
            edges = groups+body
            shift = len(edges)
            printed = [(i+1, (shift+abs(a))*(1 if a>0 else -1), (shift+abs(b))*(1 if b>0 else -1))
                       for i,(a,b) in enumerate(edges)]
            rows = pad(printed,range(1,shift+1),shift+2*k+1)
            # The first k positive pivot literals are false at gauge zero.
            g = {p:int(p>k) for p in range(1,shift+1)}
            out = priced_horn_word(rows, 2*k+shift, gauge=g)
            assert sum(out.prices.values()) == k-1 and literal_score(rows,out.word) == out.loss == 0
            named_bits = len(out.word)
        records.append((k,len(body),len(fillings),lowest,named_bits))
    return records


def edge_rows(n, edges):
    specs = []
    for i,(u,v) in enumerate(edges):
        sites = (u,v,n+i+1)
        specs.extend((sites,c) for c in ((0,0,0),(1,1,0)))
    return make_rows(specs)


def paid_words():
    rng = Random(8143)
    records = []
    for side in (3,5,9):
        ordinary, _ = transformed(parity_packets(side),rng)
        out = priced_horn_word(ordinary,7)
        cost = sum(out.prices.values())
        assert cost == out.loss == literal_score(ordinary,out.word) == side**2
        native = 0
        if side <= 5:
            for decorated in (False,True):
                raw = [r for g in print_native(ordinary,decorated)[2] for r in g]
                received, _ = transformed(raw,rng)
                result, word = native_priced_horn_word(received,7)
                assert sum(result.prices.values()) == result.loss == literal_score(received,word) == cost
                native += len(received)
        records.append(("parity torus",side,len(ordinary),cost,native))
    comparisons = 0
    for k in (3,6,12):
        n = 3*k
        edges = [(3*i+1,3*i+2) for i in range(k)] + [(3*i+2,3*i+3) for i in range(k)]
        edges += [(3*i+1,3*i+3) for i in range(k)] + [(3*i+3,3*((i+1)%k)+1) for i in range(k)]
        ordinary, names = transformed(edge_rows(n,edges),rng)
        out = priced_horn_word(ordinary,7)
        original = {p:out.gauge[abs(names[p])] ^ (names[p]<0) for p in range(1,n+len(edges)+1)}
        price = sum(out.prices.values())
        assert k <= price <= len(edges)//2 and out.loss == literal_score(ordinary,out.word) == 0
        assert all(original[n+i+1] == 1 for i in range(len(edges)))
        assert price == sum(original[u] == original[v] for u,v in edges)
        if k == 3:
            assert min(sum(((w>>(u-1))&1) == ((w>>(v-1))&1) for u,v in edges) for w in range(1<<n)) == k
            for decorated in (False,True):
                raw = [r for b in print_native(ordinary,decorated)[2] for r in b]
                received, _ = transformed(raw,rng)
                result, word = native_priced_horn_word(received,7)
                assert k <= sum(result.prices.values()) <= len(edges)//2
                assert result.loss == literal_score(received,word) == 0
                comparisons += len(received)
        records.append(("joined triangles",k,len(ordinary),price,0))
    for a,b in combinations(range(8),2):
        if (a^b).bit_count() != 2:
            continue
        costs = [[int(v==corner) for v in range(8)] for corner in (a,b)]
        extra = 7^(a^b)
        for g in range(8):
            charge = sum(OrientedHull(row,g).worst for row in costs)
            wrong = ((g^a)&(a^b)) in (0,a^b)
            assert min(charge, sum(OrientedHull(row,g^extra).worst for row in costs)) == wrong
            comparisons += 1
    return records, comparisons


def exact_endpoint_terms():
    rng = Random(81953)
    rows = forbidden_corner(4)[0]
    model = ExteriorComponents(rows)
    prev = improved = 0
    for _ in range(240):
        keep = {c for c in model.sites if rng.randrange(2)}
        ext = {v for sites in model.sites.values() for v in sites}
        x = {v:rng.randrange(2) for v in ext}
        y = {v:rng.randrange(2) for v in ext}
        g = {p:rng.choice((-1,1)) for p in model.pivots}
        z = {p:rng.choice((-1,1)) for p in model.pivots}
        Y, W, deviations = Counter(), Counter(), Counter()
        m = b = t = n = q = k = omitted = 0
        for c,clauses in model.by_component.items():
            for p,a,d in clauses:
                u, v = abs(a),abs(d)
                site = abs(p)
                sign = 1 if p>0 else -1
                if c not in keep:
                    omitted += z[site]*sign < 0
                    continue
                head = g[site]*sign < 0
                eq = ((x[u] == (a<0)) == (x[v] == (d<0)))
                f = (y[u] == (a<0)) + (y[v] == (d<0))
                Y[site] += sign
                W[site] += sign*f
                m += 1
                b += not head
                t += f == 2
                q += 1 if f != 1 else -1
                n += (head and f==2) or (not head and f==0)
                k += f==2 and (head or not eq)
                if not head:
                    deviations[u,a<0] += 2*eq-1
                    deviations[v,d<0] += 2*eq-1
        e2 = sum(map(abs,deviations.values()))
        assert 4*k >= 3*t-b+n-e2
        rhs = Q(len(rows),2) + Q(sum(z[p]*Y[p]-g[p]*W[p] for p in g),2) + 3*(t-Q(m,4)) + Q(q,4) - e2
        assert rhs == 3*t-b+n+omitted-e2 <= 4*k+omitted
        prev += 1
        improved += n > 0
    return prev, improved


def star_marks():
    rng = Random(30581)
    # All first and second unsigned folded addresses have the same marginal before trimming.
    marginal_checks = 0
    for corner, site in product(range(8),range(3)):
        domain = 255^(1<<corner)
        projection = tuple((a>>site)&1 for a in range(8))
        for f in range(4):
            hist = [Counter(),Counter()]
            marked = [rng.choice((-1,0,1)) for _ in range(256)]
            total = failures = endpoints = 0
            for g in range(256):
                a, sa = fold(g&domain, domain)
                for flip, weight in flip_masks(f,projection,1,4):
                    b, sb = fold((g^flip)&domain, domain)
                    hist[0][a] += weight
                    hist[1][b] += weight
                    total += weight
                    endpoints += weight*(int(bool(marked[a]))+int(bool(marked[b])))
                    failures += weight*(int(marked[a] == (-1 if not sa else 1))+
                                        int(marked[b] == (-1 if not sb else 1)))
                    marginal_checks += 1
            assert hist[0] == hist[1] and len(set(hist[0].values())) == 1
            assert total > 0 and 2*failures == endpoints
    # Literal marked failures through the walk, with opposite signs at different occurrences.
    stars = [(1,-2,3,4),(-3,2,-4,1),(1,3,2,-4),(2,-1,-4,3)]
    actual = list(smooth_sections(stars,1))
    used, rules = Counter(), []
    for star in stars:
        row = []
        for v in map(abs,star):
            row.append(powered_slots(2,used[v],1))
            used[v] += 1
        rules.append(row)
    tuples = list(product(range(2),repeat=4))
    table = ordinary_rows(lift_table(stars,[tuples for e in stars],2))
    cloud = palette = 0
    def bad(literal, value):
        return value == (-1 if literal>0 else 1)
    for _ in range(64):
        spins = [rng.choice((-1,0,1)) for i in range(16)]
        value = sum(w*abs(sum(bad(v,spins[abs(v)-1]) for v in star[:2])
                          -sum(bad(v,spins[abs(v)-1]) for v in star[2:])) for _,star,w in actual)
        expect = Q(0)
        for star,rules_by_site in zip(stars,rules):
            ps = [Q(sum(w*bad(v,spins[4*(abs(v)-1)+j]) for j,w in options.items()),16)
                  for v,options in zip(star,rules_by_site)]
            expect += sum(prod(p if b else 1-p for p,b in zip(ps,bits))*abs(sum(bits[:2])-sum(bits[2:]))
                          for bits in product((0,1),repeat=4))
        assert Q(value,16**4) == expect
        cloud += len(actual)
        val = 0
        for j in range(0,len(table),2):
            val += abs(sum(bad(v,spins[abs(v)-1]) for v in table[j][1:])-
                       sum(bad(v,spins[abs(v)-1]) for v in table[j+1][1:]))
        price = Q(0)
        for star in stars:
            ps = [Q(sum(bad(v,spins[2*(abs(v)-1)+i]) for i in range(2)),2) for v in star]
            price += sum(prod(p if b else 1-p for p,b in zip(ps,bits))*abs(sum(bits[:2])-sum(bits[2:]))
                         for bits in product((0,1),repeat=4))
        assert Q(val,len(tuples)) == price
        palette += len(table)
    return marginal_checks,cloud,palette


def constants():
    eta = Q(1,2**25)
    assert Q(9,16)+464*eta < 30*Q(137,1000)**2
    assert Q(1,4) < 30*Q(913,10000)**2
    assert Q(1,2)+464*eta < 30*Q(1295,10000)**2
    noise = 120*eta + 2*eta/(1-eta)
    assert Q(137,1000)+Q(913,10000)+noise < Q(229,1000)
    assert Q(1295,10000)+noise < Q(13,100)
    assert 40*eta < Q(11,10000)**2
    def floor(mark):
        return (Q(1,2)-mark/2-2*Q(11,10000)-72*eta)/4
    assert floor(Q(229,1000)) > Q(958,10000) > Q(3,32)
    assert floor(Q(13,100)) > Q(108,1000)
    return floor(Q(229,1000)), floor(Q(13,100))


def signed_sum_variances():
    def totals(one):
        mass = [Q(1)]
        for _ in range(15):
            updated = [Q(0)]*(len(mass)+2)
            for j,a in enumerate(mass):
                for k,b in enumerate(one):
                    updated[j+k] += a*b
            mass = updated
        return mass
    checked = 0
    for i,j in product(range(9),range(-4,5)):
        p,c = Q(i,8),Q(j,4)
        def counts(covariance):
            two = p*(1+covariance)/4
            one = p*(1-covariance)/2
            assert one+2*two == p
            return 1-one-two, one, two
        a,b = counts(c),counts(-c)
        assert (a[1]+4*a[2]+b[1]+4*b[2])/2 == 3*p/2
        am,bm = totals(a),totals(b)
        first = sum(abs(u-v)*x*y for u,x in enumerate(am) for v,y in enumerate(bm))
        second = sum((u-v)**2*x*y for u,x in enumerate(am) for v,y in enumerate(bm))
        assert first**2 <= second == 30*(3*p/2-p*p) <= 30*Q(9,16)
        checked += 1
    return checked


if __name__ == "__main__":
    print("all literal ternary hull atoms and their original meet witnesses",exact_hulls(),flush=True)
    print("distinct-contact face criterion and conditional orientation prices",active_characterization(),flush=True)
    print("growing meet arities, exclusions, exterior completions, sharp costs and named word",multiple_meets(),flush=True)
    print("scored paid words on the two physical families",paid_words(),flush=True)
    print("exact mixed-price and endpoint identities",exact_endpoint_terms(),flush=True)
    print("folded joint marked atoms, walk and color-table failure counts",star_marks(),flush=True)
    print("exact signed 15+15 marked-failure laws with heterogeneous side variances",signed_sum_variances(),flush=True)
    print("certified mixed charge and full hull floors",constants(),flush=True)
