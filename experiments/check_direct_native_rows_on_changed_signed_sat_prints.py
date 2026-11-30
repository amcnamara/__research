"""Direct native costs on repeated signed stars, including short periods and incompatible pair cycles."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows
from direct_native_costs_on_pooled_numbered_sat_stars import (
    bank_costs, native_piece_fit, numbered_native_pair, pair_graph, parity_section,
    pivot_minimum, pool_stars, refit_active_pairs,
)
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def identity(rows):
    return {abs(v): (abs(v), 0) for row in rows for v in row[1:]}


def pool_raw(raw, coords=None):
    return pool_stars(((raw[i:i+30], 1) for i in range(0, len(raw), 30)),
                      identity(raw) if coords is None else coords)


def star_costs(star, bits):
    result = [0, 0]
    for p, a, b in star:
        if bits[abs(a)] == (a<0) and bits[abs(b)] == (b<0):
            result[p<0] += 1
    return result


def covariance():
    cases = 0
    for x,y,p,sp,sa,sb in product(range(2), repeat=6):
        price = sum(int((p ^ sp) == 0 and (x ^ t ^ sa) == 0 and (y ^ t ^ sb) == 0) for t in (0, 1))
        assert price == (p == sp and (x ^ y) == (sa ^ sb))
        cases += 1
    rng = Random(7378)
    raw_frame = tuple(v if rng.getrandbits(1) else -v for v in range(1, 61))
    raw = ordinary_rows([(0, raw_frame), (1, raw_frame)])
    original, other = raw[:30], raw[30:]
    for i, (p, a, b) in enumerate(other):
        if i%3:
            a,b = -b,-a
        other[i] = (-p,a,b)
    rng.shuffle(other)
    both = tuple(original)+tuple(other)
    coords = {v: (100+v, rng.getrandbits(1)) for v in range(1, 61)}
    factors = pool_stars(((original,3),(other,5)), coords)
    assert len(factors) == 30 and {data[2] for data in factors.values()} == {8}
    for _ in range(128):
        chart = {site: rng.getrandbits(1) for site,_ in coords.values()}
        physical = {v: chart[t]^phase for v,(t,phase) in coords.items()}
        inverse = {v: 1-b for v,b in physical.items()}
        common = separate = 0
        for star, n in ((original,3),(other,5)):
            a,b = star_costs(star,physical), star_costs(star,inverse)
            common += n*min(x+y for x,y in zip(a,b))
            separate += n*(min(a)+min(b))
        assert separate <= common == pivot_minimum(factors, chart)
    # A shared raw pivot can be strictly more expensive than optimizing both separately.
    extreme = [(61 if j < 15 else -61, (1 if j < 15 else -1)*(2*j+1),
                (1 if j < 15 else -1)*(2*j+2)) for j in range(30)]
    zero = dict.fromkeys(range(1,61),0)
    assert min(star_costs(extreme,zero)) == min(star_costs(extreme,dict.fromkeys(zero,1))) == 0
    assert pivot_minimum(pool_stars(((extreme,1),), identity(extreme)),zero) == 15
    return cases, 128, len(both)


def adversarial_banks(n):
    """Each active matching meets seven violated and eight satisfied edges in the zero exterior."""
    frames = []
    for i in range(n):
        frame = []
        for j in range(30):
            start = 2*((i+j)%n)+1
            if j < 7 or j >= 15:
                sign = 1 if j < 3 or 15 <= j < 22 else -1
                frame.extend((sign*start, sign*(start+1)))
            else:
                frame.extend((start, -(start+1)))
        frames.append((i, tuple(frame)))
    return ordinary_rows(frames)


def checked_native_costs(raw, word):
    output = []
    stars = {abs(raw[i][0]): raw[i:i+30] for i in range(0,len(raw),30)}
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row for block in blocks for row in block]
        mapping = {abs(v): abs(v) for c in printed for v in c}
        costs = []
        for t in (0,1):
            physical, cost = complete_literal_word(printed, raw, decorated, mapping, stars,
                                                   {v: x^t for v,x in word.items()})
            assert set(physical) == set(mapping) and loss(printed,physical) == cost
            costs.append(cost)
        output.append((len(printed),tuple(costs)))
    return output


def strict_fixed_point():
    out = []
    for n in (32, 96):
        raw = adversarial_banks(n)
        factors = pool_raw(raw)
        zero = dict.fromkeys(identity(raw),0)
        assert all(sorted(cost) == [7,15] for cost in bank_costs(factors,zero).values())
        fixed, cost, rounds = refit_active_pairs(factors,zero,12)
        assert cost == 7*n and rounds == 0 and fixed == zero
        assert all(pivot_minimum(factors,dict(zero)|{v:1}) > cost for v in zero)
        negative = checked_native_costs(raw,zero)
        assert all(costs == (3*n,4*n) and 16*min(costs) > 45*n for _,costs in negative)
        section = parity_section(factors,0)
        assert section.cyclic_rank == section.cost == section.forest_charge == 0
        assert all(costs == (0,0) for _,costs in checked_native_costs(raw,section.word))
        out.append((n, len(factors), cost, negative))
    return out


def signed_triangle_gates(clauses, nvars):
    """For each old clause, its three false literals activate an odd signed triangle."""
    banks = [[[], []] for _ in range(nvars)]
    for j, clause in enumerate(clauses):
        assert len(clause) == len(set(map(abs,clause))) == 3
        sites = tuple(3*j+i+1 for i in range(3))
        for k, lit in enumerate(clause):
            banks[abs(lit)-1][lit<0].append((sites[k],sites[(k+1)%3]))
    next_site = 3*len(clauses)+1
    frames = []
    for i, pair in enumerate(banks):
        for bank in pair:
            assert len(bank) <= 15
            while len(bank) < 15:
                bank.append((next_site, -(next_site+1)))
                next_site += 2
        frames.append((i,tuple(v for bank in pair for edge in bank for v in edge)))
    return ordinary_rows(frames)


def triangle_prices():
    tests = 0
    outcomes = []
    all_rows = [tuple((i+1)*(-1 if corner>>i&1 else 1) for i in range(3)) for corner in range(8)]
    for clauses in (all_rows[:4], all_rows[:-1], all_rows):
        raw = signed_triangle_gates(clauses,4)
        pivot_start = min(abs(p) for p,_,_ in raw)
        factors = pool_raw(raw)
        assert max(map(len,nx.connected_components(pair_graph(factors)))) == 3
        costs = []
        for z in product((0,1),repeat=4):
            actual = sum(all(z[abs(lit)-1] == (lit<0) for lit in clause) for clause in clauses)
            ext = dict.fromkeys(identity(raw),0)
            active = [row for row in raw if z[abs(row[0])-pivot_start] == (row[0]<0)]
            units = 0
            for j in range(len(clauses)):
                tri = tuple(range(3*j+1,3*j+4))
                local = [(a,b) for _,a,b in active if abs(a) in tri]
                def price(bits):
                    y = dict(zip(tri,bits))
                    return sum(y[abs(a)]^y[abs(b)] == ((a<0)^(b<0)) for a,b in local)
                best = min(product((0,1),repeat=3),key=price)
                ext.update(zip(tri,best))
                units += price(best)
                tests += 8
            assert units == actual
            # Every private pad has opposite literal signs at equal raw bits.
            opposite = {v: 1-b for v,b in ext.items()}
            shared = sum(star_costs(raw[30*i:30*i+30],ext)[z[i]]+
                         star_costs(raw[30*i:30*i+30],opposite)[z[i]] for i in range(4))
            assert shared == actual
            costs.append(actual)
        initial = parity_section(factors,0)
        assert initial is not None   # all unconstrained edge variables have a joint model
        outcomes.append((len(clauses),min(costs),initial.cyclic_rank))
    assert [v for _,v,_ in outcomes] == [0,0,1]
    return tests, outcomes


def cyclic_section():
    rng = Random(76881)
    frames = []
    fresh = 9
    for i in range(6):
        public = list(range(1, 9))
        rng.shuffle(public)
        banks = [[], []]
        for a,b in zip(public[::2], public[1::2]):
            bank, sign = rng.randrange(2), rng.randrange(2)
            banks[bank].append((a, -b if sign else b))
        for bank in banks:
            while len(bank) < 15:
                bank.append((fresh, -(fresh+1)))
                fresh += 2
        frames.append((i, tuple(v for bank in banks for edge in bank for v in edge)))
    raw = ordinary_rows(frames)
    factors = pool_raw(raw)
    first, integrated = parity_section(factors,0), parity_section(factors,8)
    assert (first.cost, integrated.cyclic_rank, integrated.tries, integrated.cost) == (3,7,21,0)
    native = checked_native_costs(raw,integrated.word)
    assert all(costs == (0,0) for _,costs in native)
    return first.cost,integrated.cyclic_rank,integrated.tries,native


def split_one_type(raw):
    names = sorted(identity(raw))
    chosen, twin = names[0], names[-1]+1
    result = []
    for i,(p,a,b) in enumerate(raw):
        if (i//30)%4 >= 2:
            a = (-twin if a > 0 else twin) if abs(a) == chosen else a
            b = (-twin if b > 0 else twin) if abs(b) == chosen else b
        result.append((p+(1 if p>0 else -1),a,b))
    return result, chosen, twin


def raw_packets():
    results = []
    for subset, spacing, both, h in ((range(8),64,False,1), ((0,1,4,5),64,False,1),
                                     (range(8),12,True,1)):
        s = exchanged_source(1,spacing,old_gauge=301,swap_both=both)
        assert loss(s.rows,s.witness) == 0
        assert len(s.changed) == 2*len(s.active)
        assert set(Counter(abs(v) for row in s.rows for v in row).values()) == {5}
        if both:
            assert all(len({(abs(v)-1)//3 for v in s.rows[i]}) == 3 for i in s.changed)
            assert F(1,84) < F(len(s.changed),len(s.rows)) == F(1,30) < F(1,28)
        inv = exchange_inventory(s,subset=subset,heavy=h,seed=9053)
        raw = numbered_rows(inv,4)
        pivots = len(raw)//30
        limit = 3*(pivots.bit_length()-1)
        factors = pool_raw(raw)
        local = native_piece_fit(factors,limit)
        assert local.arity == 2 and local.largest_bundle == 4 and local.cost == 0
        section = parity_section(factors,limit)
        assert section.cyclic_rank == 3 and section.cost == 0
        if both:
            raw, original, twin = split_one_type(raw)
            candidates = list(full_block_quotients(record_source(raw),(2,4)))
            assert [length for length,_ in candidates] == [2,4]
            coords = candidates[-1][1].coordinates
            assert coords[original][0] == coords[twin][0] and coords[original][1] != coords[twin][1]
            repro = pool_raw(raw,coords)
            assert parity_section(repro,limit).cost == native_piece_fit(repro,limit).cost == 0
        for decorated in (False,True):
            _,_,blocks = print_native(raw,decorated)
            printed = [c for block in blocks for c in block]
            Random(2607).shuffle(printed)
            for exact_section in (False,True):
                pair = numbered_native_pair(printed,use_pair_section=exact_section)
                assert pair.costs == tuple(loss(printed,w) for w in pair.words) == (0,0)
                assert all(set(w) == {abs(v) for c in printed for v in c} for w in pair.words)
                assert pair.shared_cost == 0
                results.append((pivots,len(printed),pair.method,pair.block_length,local.cut,
                                local.before_refit,local.rounds,pair.costs))
    return results


def local_optima():
    rng = Random(75375)
    checks = 0
    for r in range(48):
        n = 5+r%4
        rows = {}
        for p in (-1,-2,-3):
            for a,b in rng.sample(list(combinations(range(1,n+1),2)),rng.randrange(1,6)):
                rows[p,a,b] = rng.randrange(2),rng.randrange(2),rng.randrange(1,11)
        limit = 5+r%3
        got = native_piece_fit(rows,limit,tolerance=F(1,128),bundle=bool(r%2))
        verts = list(pair_graph(rows))
        optimum = min(pivot_minimum(rows,dict(zip(verts,bits)))
                      for bits in product((0,1),repeat=len(verts)))
        assert optimum <= got.cost <= got.before_refit <= optimum+got.cut
        d = 1-got.packing.preserved/sum(t[2] for t in rows.values())
        total = sum(t[2] for t in rows.values())
        assert got.cut <= got.expected <= total*got.arity*d/(1+(got.arity-1)*d)
        assert 0 <= got.packing.upper-got.packing.preserved <= F(total,128)
        checks += 1 << len(verts)
    return checks


def transfer_arithmetic():
    e = F(1,2**25)
    distortion = (1+e)**2/((1-e)*(1-2*e))
    deficit = distortion*F(1,21)+F(1,8192)
    assert 30*2*deficit/(1+deficit) < F(274,100) < F(45,16)
    scalar_only = distortion*(F(1,30)-F(1,3600))+F(1,8192)
    assert 30*3*scalar_only/(1+2*scalar_only) < F(281,100) < F(45,16)
    tv_deficit = (1+e)*(F(1,21)+2*e)/(1-6*e)+F(1,8192)
    assert 30*2*tv_deficit/(1+tv_deficit) < F(274,100)
    symmetric = (1+e)*(F(1,10)+2*e)/(1-6*e)+F(1,8192)
    assert 15*2*symmetric/(1+symmetric) < F(274,100) < F(45,16)
    old = []
    for both in (False,True):
        source = exchanged_source(1,12,old_gauge=301,swap_both=both)
        bad = 0
        for row in source.rows:
            homes = [(abs(v)-1)//3 for v in row]
            bad += min(sum(abs(v-c)>1 for v in homes) for c in homes)
        theta = F(len(source.changed),len(source.rows))
        beta = F(bad,3*len(source.rows))
        assert beta == theta*(2 if both else 1)/3
        old.append((bad, beta, 1-(1-beta)**2))
    return old,float(30*2*deficit/(1+deficit)),float(30*3*scalar_only/(1+2*scalar_only))


if __name__ == "__main__":
    print("Literal truth, transported pivot frames and strict joint-price test",covariance(),flush=True)
    print("Exact raw factor costs against exhaustive exterior optima",local_optima(),flush=True)
    print("Shared-pivot fixed points above native cutoff, and exact zero sections",strict_fixed_point(),flush=True)
    print("Odd-triangle prices over every old word",triangle_prices(),flush=True)
    print("Cycle-complete binary section after the initial relaxed word",cyclic_section(),flush=True)
    print("Generic bundle and unbundled limiting native sum bounds",transfer_arithmetic(),flush=True)
    print("Two independently scored complete words, each original layout",raw_packets(),flush=True)
