"""Price arbitrary disjoint fair physical pairs and score two received native printers."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb
from random import Random

from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_individual_pairs_on_linear_signed_sat_stars import joined_tiles
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


@cache
def cost(i, j, a=0, b=0):
    """Full enumeration by the numbers of independent critical rows in the two banks."""
    total = sum(min(a+x, b+y) * comb(i,x) * comb(j,y) * 3**(i+j-x-y)
                for x in range(i+1) for y in range(j+1))
    return Fraction(total, 4**(i+j))


def partial_matchings(points):
    if not points:
        yield ()
        return
    u, *rest = points
    yield from partial_matchings(rest)
    for i,v in enumerate(rest):
        for matching in partial_matchings(rest[:i] + rest[i+1:]):
            yield ((u,v), *matching)


def local_profiles():
    # Two rows per bank, eight signed truth bits. Gauge all literals positive.
    # Give every unsigned matching every sign assignment at once by bucketing words.
    mass = []
    for word in range(256):
        flags = [(word >> (2*i)) & 3 == 0 for i in range(4)]
        mass.append((sum(flags[:2]), sum(flags[2:])))
    best = {}
    extended = {}
    comparisons = signed = 0
    for pairs in partial_matchings(list(range(8))):
        t = len(pairs)
        joint = [Counter() for _ in range(1 << t)]
        for word, atoms in enumerate(mass):
            phase = sum((((word >> u) ^ (word >> v)) & 1) << j
                        for j,(u,v) in enumerate(pairs))
            joint[phase][atoms] += 1
            comparisons += 1
        for counts in joint:
            scale = counts.total()
            assert scale == 1 << (8-t)
            price = Fraction(sum(n*min(x,y) for (x,y),n in counts.items()), scale)
            full = sum(n*cost(13,13,x,y) for (x,y),n in counts.items()) / scale
            assert price >= cost(max(0,2-t),2)
            assert full >= cost(15-t,15)
            best[t] = min(best.get(t,price),price)
            extended[t] = min(extended.get(t,full),full)
            signed += 1
    assert all(best[t] == cost(max(0,2-t),2) for t in best)
    assert extended[1] == cost(14,15) and extended[2] == cost(13,15)
    print("Four-row signed couplings and full fifteen-row-bank extensions",
          signed, comparisons, tuple(best.values()), flush=True)


def geometry_constants():
    mu = cost(15,15)
    cutoff = Fraction(45,16)
    degree = 3571320
    for i in range(16):
        for j in range(16):
            t = 30-i-j
            assert cost(i,j) >= cost(max(0,15-t),15) >= mu*(1-Fraction(t,15))
    gain = [mu-cost(15-t,15) for t in range(16)]
    assert all(gain[t+2]-gain[t+1] >= gain[t+1]-gain[t] for t in range(14))
    # Independently maximize over allocations to five stars with each exact budget.
    prices = [Fraction(0)]
    for k in range(1,6):
        new = []
        for t in range(15*k+1):
            new.append(max(prices[t-i]+gain[i] for i in range(16)
                           if 0 <= t-i < len(prices)))
        prices = new
        assert all(p == (t//15)*mu + gain[t%15] for t,p in enumerate(prices))
    threshold = 2*mu/(mu-cutoff)
    gap = mu*(1-Fraction(2,degree))-cutoff
    required_edges_per_site = (1-cutoff/mu)*degree/4
    assert 1219 < threshold < 1220 and 1464 < required_edges_per_site < 1465
    assert Fraction(4618689,10**9) < gap < Fraction(4618690,10**9)
    crowded_mass = (required_edges_per_site-Fraction(10,9))/(degree-Fraction(10,9))
    assert Fraction(4097,10**7) < crowded_mass < Fraction(4098,10**7)
    # The distinct matching-packing lift bounds sites by 40 eta times the ROW count.
    other_gap = mu*(1-Fraction(40,2**25))-cutoff
    assert other_gap > Fraction(4616,10**6)
    print("Required pairs per pivot, cap per pivot, excess per pivot and tail coefficient",
          15*(1-cutoff/mu), Fraction(30,degree), float(gap), float(gap**2/(60*degree)),
          "second lift excess", float(other_gap), flush=True)


def block_checks():
    # Stars of a cyclic incidence graph and private leaf contacts. A cycle becomes
    # possible exactly when a block contains every one of the shared sites.
    tested = 0
    for k in range(3,10):
        stars = [{i,(i+1)%k,k+i} for i in range(k)]
        for mask in range(1 << (2*k)):
            chosen = {v for v in range(2*k) if mask >> v & 1}
            if not chosen:
                continue
            charge = sum(max(0,len(star & chosen)-1) for star in stars)
            if charge >= len(chosen):
                assert all(i in chosen for i in range(k))
            if all(i in chosen for i in range(k)):
                assert charge == len(chosen)
            tested += 1
    print("Complete block intersections on cycles with private leaves",tested,flush=True)


def distinct_site_checks():
    # The common contacts of the two banks can be in the same or different rows.
    # Extra ordinary names are private to each star. All row selections below
    # come from the chosen group's actual endpoints.
    stars = []
    point = 9
    for i,(u,v) in enumerate(combinations(range(1,9),2)):
        a,b = point, point+1
        point += 2
        stars.append(((u,a),(v,b)) if i%2 else ((u,v),(a,b)))
    sparse = dense = 0
    for mask in range(1,1<<11):
        group = {1+i for i in range(11) if mask >> i & 1}
        sites = set()
        t = q = p = 0
        for i,star in enumerate(stars):
            hits = sum(v in group for row in star for v in row)
            if hits < 2:
                continue
            t += hits
            p += 1
            sites.add(-1-i)
            for row in star:
                if group.intersection(row):
                    q += 1
                    sites.update(row)
        e = t-p
        assert len(sites) <= len(group)+2*q-e and q <= 2*e
        if 20*len(sites) > 39*q:
            assert 9*e < 10*len(group)
            sparse += 1
        elif 9*e >= 10*len(group):
            dense += 1
    assert sparse and dense
    print("Actual ordinary-row group charges, sparse and dense controls",sparse,dense,flush=True)


def repaired_geometry():
    half = 32
    copies = 2*half
    base = [tuple(range(1,5)), tuple(range(-1,-5,-1))]
    places = {v:list(range(copies)) for v in base[0]}
    for j in range(4):
        places[-1-j] = [i//half*half + (i+j)%half for i in range(copies)]
    places[-1][0], places[-1][1] = places[-1][1], places[-1][0]
    lift = SocketLift(base, copies, 2, placements=places, by_sign=True)

    def check_layout():
        double_contacts = Counter()
        signs = Counter()
        for _,frame in lift.materialize():
            names = sorted(map(abs,frame))
            assert len(set(names)) == 4
            double_contacts.update(combinations(names,2))
            signs.update(frame)
        assert len(signs) == 8*copies and set(signs.values()) == {1}
        assert set(signs) == {-v for v in signs}
        return sum(n-1 for n in double_contacts.values())

    assert check_layout() > 0
    repairs = lift.remove_short_cycles(4,32)
    assert repairs and check_layout() == 0
    joins = lift.join_components()
    assert joins and check_layout() == 0
    print("Same-signed socket transpositions and joins at one row per bank",
          len(repairs),len(joins),flush=True)


def critical_counts(star, exterior):
    counts = [0,0]
    for p,a,b in star:
        if exterior[abs(a)] == (a<0) and exterior[abs(b)] == (b<0):
            counts[p<0] += 1
    return counts


def crossed_row_laws(first):
    positive = next(row for row in first if row[0]>0)
    negative = next(row for row in first if row[0]<0)
    _,a,b = positive
    _,c,d = negative
    prices = []
    for opposite in (False,True):
        counts = Counter()
        relation = int(opposite) ^ (a<0) ^ (c<0)
        for word in range(8):
            bits = {abs(a):word&1, abs(b):(word>>1)&1, abs(d):word>>2}
            bits[abs(c)] = bits[abs(a)]^relation
            counts[tuple(critical_counts((positive,negative),bits))] += 1
        prices.append(sum(n*cost(14,14,x,y) for (x,y),n in counts.items())/8)
        assert counts[1,1] == int(not opposite)
    # The empty, singly hit and doubly hit cases above include signed literals.
    # Keeping these cross-bank marginals fair and choosing equal with probability
    # 1/3 gives a joint critical probability of 1/24.
    tie = Fraction(sum((comb(14,i)*3**(14-i))**2 for i in range(15)), 4**28)
    assert prices == [cost(15,15)+tie/16,cost(15,15)-tie/16]
    assert (prices[0]+2*prices[1])/3 == cost(15,15)-tie/48
    return a,c


def named_inputs(decorated):
    original, plant = joined_tiles(1)
    printed = printed_rows(original, decorated)
    source, mode = record_from_native(printed)
    assert mode == decorated and list(source.rows) == list(original)
    stars = {record.pivot:source.rows[30*j:30*j+30] for j,record in enumerate(source.stars)}
    incidence = Counter()
    together = set()
    for star in stars.values():
        names = [abs(v) for _,a,b in star for v in (a,b)]
        assert len(set(names)) == 60
        incidence.update(names)
        local = set(combinations(sorted(names),2))
        assert together.isdisjoint(local)
        together.update(local)
    assert len(stars) == 732 and set(incidence.values()) == {12}
    first = next(iter(stars.values()))
    pairs = [(abs(a),abs(b),1^(a<0)^(b<0)) for p,a,b in first if p>0]
    by_target = {v:(u,phase) for u,v,phase in pairs}
    # Only the selected star contains any complete pair. The optimal loss there
    # is always zero. Every other star has all sixty independent fair values.
    for other in list(stars.values())[1:]:
        names = {abs(v) for _,a,b in other for v in (a,b)}
        assert all(u not in names or v not in names for u,v,_ in pairs)
    initial_mean = (len(stars)-1)*cost(15,15)
    assert initial_mean > Fraction(45*len(stars),16)
    rng = Random(303372)
    outputs = []
    for sample in range(3):
        x = {v:rng.randrange(2) for v in sorted(incidence) if v not in by_target}
        x.update({v:x[u]^phase for v,(u,phase) in by_target.items()})
        assert critical_counts(first,x)[0] == 0
        outputs.extend((x,{v:1-bit for v,bit in x.items()}))
    a,c = crossed_row_laws(first)
    for opposite in (False,True):
        x = {v:rng.randrange(2) for v in sorted(incidence) if v != abs(c)}
        x[abs(c)] = x[abs(a)] ^ (a<0) ^ (c<0) ^ opposite
        outputs.extend((x,{v:1-bit for v,bit in x.items()}))
    outputs.extend(dict.fromkeys(incidence,bit) for bit in (0,1))
    outputs.append(plant)
    costs = []
    name_map = {abs(l):abs(l) for row in printed for l in row}
    for x in outputs:
        direct = sum(min(critical_counts(star,x)) for star in stars.values())
        word, reported = complete_literal_word(printed,source.rows,decorated,name_map,stars,x)
        assert set(word) == set(name_map) and all(bit in (0,1) for bit in word.values())
        actual = sum(all(word[abs(l)] == (l<0) for l in row) for row in printed)
        assert actual == reported == direct
        costs.append(actual)
    assert costs[-1] == 0
    assert costs[:6] == [2034,2111,2048,2047,2058,2049]
    assert costs[-3:] == [3805,3466,0]
    print("Bare/decorated, pivots, names, pinned pairs, mean, full costs, clauses and final word digest",
          decorated,len(stars),len(incidence),len(pairs),float(initial_mean),costs,len(printed),
          sha256(bytes(word[v] for v in sorted(word))).hexdigest(),flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--native", choices=("bare","decorated"))
    args = parser.parse_args()
    if args.native:
        named_inputs(args.native == "decorated")
    else:
        local_profiles()
        geometry_constants()
        block_checks()
        distinct_site_checks()
        repaired_geometry()
