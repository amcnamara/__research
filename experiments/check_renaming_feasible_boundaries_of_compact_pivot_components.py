"""Check the signed prime solver, named positive words, and the hard-image meet obstruction."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from balanced_pivot_degree_reduction import compiled_sections
from check_local_word_lists_at_balanced_pivots import forbidden_corner, signed_path
from check_one_sided_pivot_costs import parity_packets
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_switching_the_total_loss_of_pivot_tables import corner_packet, make_rows
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_unequal_pivot_stars_from_folded_queries import flip_masks, fold
from high_girth_tables_for_balanced_pivot_sources import lift_table, ordinary_rows, powered_slots, smooth_sections
from joint_projection_clause_forest import minimal_clauses
from one_sided_pivot_costs import pin_price
from reconciling_local_words_at_balanced_pivots import distinct_component_slots
from renaming_feasible_boundaries_of_compact_pivot_components import (
    component_primes, horn_component_word, largest_complementary_meets, native_horn_word,
)
from small_components_of_the_balanced_exterior import ExteriorComponents
from switching_the_total_loss_of_pivot_tables import local_tables, mixed_ranges


def all_relations():
    bits = tuple(product((0, 1), repeat=3))
    checks = 0
    for mask in range(256):
        allowed = {x for i, x in enumerate(bits) if mask >> i & 1}
        prime = minimal_clauses((1, 2, 3), allowed)
        for gauge in bits:
            oriented = all(sum((v > 0) ^ gauge[abs(v)-1] for v in row) <= 1 for row in prime)
            closed = all(tuple(g ^ ((a ^ g) & (b ^ g)) for a, b, g in zip(x, y, gauge)) in allowed
                         for x in allowed for y in allowed)
            assert oriented == closed
            checks += 1
    return checks


def tetrahedron_menus():
    bits = tuple(product((0, 1), repeat=3))
    exteriors = tuple(product((0, 1), repeat=4))
    scored = 0
    for bad in bits:
        packet = corner_packet((1, 2, 3), bad, 4)
        supports = []
        for y in exteriors:
            support = {x for x in bits if literal_score(packet, dict(enumerate(x+y, 1))) == 0}
            supports.append(support)
            scored += 8 * len(packet)
        allowed = set(bits)-{bad}
        assert set.union(*supports) == allowed
        assert all(a | b != allowed for a, b in combinations(supports, 2))
        assert any(set.union(*t) == allowed for t in combinations(supports, 3))
    return scored


def torus(side):
    specs = []
    for i, j in product(range(side), repeat=2):
        sites = (1+i*side+j, 1+((i+1) % side)*side+j, 1+i*side+(j+1) % side)
        specs.extend((sites, x) for x in product((0, 1), repeat=3) if sum(x) == 2)
    return make_rows(specs)


def named_controls():
    rng = Random(270411)
    checked = []
    for side in (3, 5, 9):
        received, names = transformed(torus(side), rng)
        result = horn_component_word(received, 7)
        assert result.loss == literal_score(received, result.word) == 0
        assert all(result.orientation[abs(names[p])] == (names[p] < 0) for p in range(1, side*side+1))
        model = ExteriorComponents(received)
        assert nx.is_connected(model.interaction)
        tables = local_tables(model, 7)
        assert all(lo < 0 < hi for lo, hi in mixed_ranges(tables, 8).values())
        assert all(pin_price(tables, p, {}, 8) == (3, 3) for p in model.pivots)
        assert len(tables) == 3*side*side and all(len(cs) == 1 for cs in result.primes.values())
        native = 0
        if side <= 5:
            for decorated in (False, True):
                raw = [row for block in print_native(received, decorated)[2] for row in block]
                printed, _ = transformed(raw, rng)
                solved, word = native_horn_word(printed, 7)
                assert solved.loss == literal_score(printed, word) == 0
                native += len(printed)
        checked.append((side, len(received), len(tables), native))
    parity = parity_packets(3)
    assert horn_component_word(parity, 7).status == "orientation conflict"
    return checked


def long_relations():
    checks = []
    for g in (3, 4):
        rows, first = forbidden_corner(g)
        model = ExteriorComponents(rows)
        key, f = next(iter(local_tables(model, 4*g).items()))
        assert distinct_component_slots(model)
        assert component_primes(model.by_component[key], f) == (tuple(range(1, 2*g+1)),)
        assert all(f.costs[x] == (not any(x)) for x in f.costs)
        assert horn_component_word(rows, 4*g).loss == 0
        offset = max(abs(v) for row in first for v in row)+1
        edges = signed_path(g, offset, offset+1, True) + signed_path(g, offset, offset+g, False)
        opposed = pad(list(first)+[(-i,a,b) for i,(a,b) in enumerate(edges, 1)],
                      range(1, 2*g+1), offset+2*g)
        joined = ExteriorComponents(opposed)
        targets = local_tables(joined, 4*g)
        assert distinct_component_slots(joined) and len(targets) == 2
        assert horn_component_word(opposed, 4*g).status == "orientation conflict"
        for omit in targets:
            dropped = horn_component_word(opposed, 4*g, omit=(omit,))
            softened = horn_component_word(opposed, 4*g, ceilings={omit: 1})
            assert dropped.word is not None and dropped.loss == literal_score(opposed, dropped.word)
            assert softened.word is not None and softened.loss == literal_score(opposed, softened.word) <= 1
        for mask in (0, 1, 7, 2**(2*g)-1):
            gauge = {p:(mask>>(p-1))&1 for p in joined.pivots}
            meets = largest_complementary_meets(joined, gauge, 4*g)
            for c, m in meets.items():
                assert targets[c].costs[m.first] == targets[c].costs[m.second] == 0
                assert m.cost == targets[c].costs[m.meet]
        checks.append((g, len(rows), len(f.costs), len(opposed)))
    return checks


def endpoint_discrepancy():
    rng = Random(27017)
    tested = positive = 0
    for n in range(3, 7):
        allbits = tuple(product((0, 1), repeat=n))
        for _ in range(10):
            edges = [(i,j,rng.randrange(2),rng.randrange(2),rng.randrange(2))
                     for i,j in combinations(range(n),2) if rng.random() < .9]
            b = sum(low for *_,low in edges)
            masks = [sum(((y[i] == a) and (y[j] == c)) << k
                         for k,(i,j,a,c,_) in enumerate(edges)) for y in allbits]
            errors = 0
            for x in allbits:
                support = 0
                twice = Counter()
                for k,(i,j,a,c,low) in enumerate(edges):
                    if not low:
                        continue
                    eq = (x[i] ^ a) == (x[j] ^ c)
                    support |= int(eq) << k
                    twice[i,a] += 2*eq-1
                    twice[j,c] += 2*eq-1
                e2 = sum(map(abs, twice.values()))
                errors += e2
                for d in masks:
                    price = (d & ~support).bit_count()
                    assert 4*price >= 3*d.bit_count()-b-e2
                    positive += price > 0
                    tested += 1
            assert errors**2 <= 4*len(allbits)**2*n*b
    return tested, positive


def mark_law():
    # Restrict an actual uniform right table to a proper clause, fold the first name,
    # and sum all second-table noise with its integer mass on each signed left query.
    first_checks = 0
    for corner, site in product(range(8), range(3)):
        domain = 255 ^ (1 << corner)
        projection = tuple((i >> site) & 1 for i in range(8))
        laws = []
        for f in range(4):
            first = Counter()
            for g in range(256):
                name = fold(g & domain, domain)[0]
                for delta, weight in flip_masks(f, projection, 1, 4):
                    first[name] += weight
                    first_checks += 1
            laws.append(first)
        assert len(laws[0]) == 64 and all(law == laws[0] for law in laws)
    # Test every binary mark of the eight indexed first names on actual injective samples.
    groups = {91: ([(1,3),(2,4)],[(2,3),(1,4)])}
    samples = tuple(compiled_sections(groups, 1, 4, 2))
    for mask in range(256):
        marginals = Counter()
        for _, _, rows in samples:
            for p,a,_ in rows:
                marginals[p>0] += (mask>>(abs(a)-1)) & 1
        assert marginals[False] == marginals[True]
    h = 15
    c = Q(comb(2*h,h), 2**(2*h+1))
    masses = [[Q(comb(h,i))*p**i*(1-p)**(h-i) for i in range(h+1)]
              for p in (Q(i,16) for i in range(17))]
    tested = 0
    for a, u in enumerate(masses):
        for b, v in enumerate(masses):
            mean = sum(x*y*abs(i-j) for i,x in enumerate(u) for j,y in enumerate(v))/(2*h)
            assert mean <= c + Q(abs(a-b), 32)
            if a == b == 8:
                assert mean == c
            tested += 1
    eta = Q(1, 2**25)
    j, error = Q(73,1000), Q(11,10000)
    assert c+32*eta < j and 40*eta < error**2
    retained = 4*(j/2 + 2*error + 54*eta)
    assert retained < Q(31,200)
    active_dropped = Q(1,2) - Q(31,400) - j/2
    assert active_dropped == Q(193,500) and active_dropped/4 > Q(3,32)
    return first_checks, len(samples)*256, tested, c, retained, active_dropped


def smoothed_marks():
    stars = [(1,-2,3,4), (-3,2,-4,1), (1,3,2,-4), (2,-1,-4,3)]
    actual = list(smooth_sections(stars, 1))
    starts = Counter()
    laws = []
    for star in stars:
        options = []
        for name in map(abs, star):
            options.append(powered_slots(2, starts[name], 1))
            starts[name] += 1
        laws.append(options)
    rng = Random(249111)
    cloud = 0
    for _ in range(96):
        bits = [rng.randrange(2) for i in range(16)]
        means = [Q(sum(bits[4*j:4*j+4]), 4) for j in range(4)]
        seen = sum(w*(bits[abs(star[0])-1] ^ bits[abs(star[2])-1]) for _,star,w in actual)
        independent = Q(0)
        global_mean = total_error = Q(0)
        for star, opts in zip(stars, laws):
            local = [Q(sum(w*bits[4*(abs(star[i])-1)+v] for v,w in opts[i].items()), 16) for i in (0,2)]
            full = [means[abs(star[i])-1] for i in (0,2)]
            independent += local[0] + local[1] - 2*local[0]*local[1]
            global_mean += full[0] + full[1] - 2*full[0]*full[1]
            total_error += sum(abs(a-b) for a,b in zip(local,full))
        assert Q(seen, 16**4) == independent and abs(independent-global_mean) <= total_error
        cloud += len(actual)
    # A four-column tuple print with independent first and third indices tests the final lift.
    # On prime alphabet five, slots are a, a+b, a+2b, a+3b.
    tuples = [tuple((a+j*b) % 5 for j in range(4)) for a,b in product(range(5), repeat=2)]
    rows = ordinary_rows(lift_table(stars, [tuples for star in stars], 5))
    final = 0
    for _ in range(96):
        bits = [rng.randrange(2) for i in range(20)]
        score = sum(bits[abs(rows[i][1])-1] ^ bits[abs(rows[i+1][1])-1] for i in range(0,len(rows),2))
        means = [Q(sum(bits[5*j:5*j+5]),5) for j in range(4)]
        expected = sum(means[abs(a)-1]+means[abs(c)-1]-2*means[abs(a)-1]*means[abs(c)-1] for a,_,c,_ in stars)
        assert Q(score,len(tuples)) == expected
        final += len(rows)
    return cloud, final


if __name__ == "__main__":
    print("all signed ternary table orientations and literal menu scores", all_relations(), tetrahedron_menus(), flush=True)
    print("growing tori, ordinary rows, components, scored physical clauses", named_controls(), flush=True)
    print("long distinct-contact prime and relaxation controls", long_relations(), flush=True)
    print("pointwise complementary-meet endpoint inequalities", endpoint_discrepancy(), flush=True)
    print("folded first-name atoms, injective stars, marks and hard-image bounds", mark_law(), flush=True)
    print("literal unsigned marks through both star lifts", smoothed_marks(), flush=True)
