"""Joint marginal pricing, received native words, and common mixed-moment certificates."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import acos, cos, pi, sin, sqrt
from random import Random

import networkx as nx

from balanced_pivot_degree_reduction import common_price
from check_choosing_pivot_polarities_before_exterior_pairs import cyclic_sources, locked_dense_source
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import matching_sides, odd_literal_word, pair_clauses, pair_trial
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_near_parity_gap import girth
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from joint_pivot_bias_and_exterior_gram import (
    AxisGram, block_gram, block_printed, block_word, conditioned_gram, dictionary_word, local_law,
    mixed_entry, opposition,
)


def local_controls():
    grids = original = 0
    for signs in product((-1, 1), repeat=3):
        p, a, b = row = tuple(s*i for i, s in enumerate(signs, 1))
        target = opposition(a, b)
        for numerator, other in product(range(-8, 9), repeat=2):
            bias, inner = F(numerator, 8), F(other, 8)
            law = local_law(row, bias, inner)
            assert min(law.values()) >= 0 and sum(law.values()) == 1
            assert sum((1-2*z) * mass for (z, _, _), mass in law.items()) == bias
            assert sum((1-2*(x^y)) * mass for (_, x, y), mass in law.items()) == inner
            for j in (1, 2):
                assert sum((1-2*bits[j]) * mass for bits, mass in law.items()) == 0
                assert sum((1-2*(bits[0]^bits[j])) * mass for bits, mass in law.items()) == 0
            defect = sum(v for (z,x,y), v in law.items() if z == (p < 0) and x^y != target)
            assert defect == max(0, ((-1 if p < 0 else 1)*bias - (-1 if target else 1)*inner)/2)
            grids += 1
        atoms = list(product((0, 1), repeat=3))
        for selection in combinations_with_replacement(atoms, 4):
            bias = F(sum(1-2*z for z, _, _ in selection), 4)
            corr = F(sum(1-2*(x^y) for _, x, y in selection), 4)
            actual = F(sum(z == (p < 0) and x^y != target for z,x,y in selection), 4)
            table = local_law(row, bias, corr)
            assert sum(v for (z,x,y), v in table.items() if z == (p<0) and x^y != target) <= actual
            original += 1
    return grids, original


def coupled_and_printed(rng):
    rows, _, sites = cyclic_sources()
    reports = []
    total = 0
    for source, pivots in ((rows, sites), locked_dense_source(Random(20261129))):
        word, spent, mean, bias, gram = block_word(source, pivots)
        pairs, earlier = pair_trial(source, pivots)
        assert spent == literal_score(source, word) <= mean < F(3*len(source), 32)
        for p, a, b in source:
            law = local_law((p,a,b), bias[abs(p)], gram.inner(abs(a), abs(b)))
            assert all(not w or z != (p<0) or x^y == opposition(a,b) for (z,x,y),w in law.items())
        reports.append((len(source), len(pairs), earlier.failed_rows, spent,
                        str(mean), sum(abs(v) for v in bias.values())))
        for decorated in (False, True):
            raw_print = [r for block in print_native(source, decorated)[2] for r in block]
            shuffled, mapping = transformed(raw_print, rng)
            physical, score, quoted = block_printed(shuffled, [abs(mapping[p]) for p in pivots])
            assert score == literal_score(shuffled, physical) <= quoted < F(3*len(source), 32)
            total += len(shuffled)
    assert reports[0][1] == 0 and reports[0][2] >= 182 and reports[0][3:] == (0, "0", 62)
    assert reports[1][1] == 64 and reports[1][3:] == (9, "63/2", 0)
    return reports, total


def ring_rows(count, rng):
    # Every star shares one exterior site with each neighbor, in different rows.
    rows = []
    fresh = 2*count + 1
    for i in range(count):
        sites = []
        for j in range(60):
            if j == 0:
                v = count + 1 + (i-1) % count
            elif j == 2:
                v = count + 1 + i
            else:
                v, fresh = fresh, fresh + 1
            sites.append(v * rng.choice((-1, 1)))
        rows.extend((i+1 if j < 15 else -(i+1), sites[2*j], sites[2*j+1]) for j in range(30))
    return rows


def dictionary_control(rng):
    rows = ring_rows(5, rng)
    groups = role_rows(rows, set(range(1, 6)))
    exact = block_gram(groups)
    grams = []
    for omitted in range(5):
        cut = {v: bit for v, (_, bit) in exact.axes.items()}
        for group in groups.values():
            for _, _, b in group[omitted::5]:
                cut[abs(b)] ^= 1
        reference = min(cut)
        graph = nx.Graph()
        graph.add_edges_from((reference, v, {"bit": bit ^ cut[reference]})
                             for v, bit in cut.items() if v != reference)
        grams.append(AxisGram(graph))
    direction = dict.fromkeys(groups, 1)
    assert all(dictionary_word(rows, set(groups), [gram], direction) is None for gram in grams)
    word, count, quote, bias, shares = dictionary_word(rows, set(groups), grams, direction)
    assert set(bias.values()) == {F(3,5)} and shares == [F(1,5)] * 5
    assert count == literal_score(rows, word) <= quote == F(len(rows), 20)
    return len(grams), tuple(map(str, shares)), str(next(iter(bias.values()))), str(quote), count


def cayley_host(prime):
    identity = (1,0,0,1)
    graph = nx.Graph()
    seen = {identity}
    pending = [identity]
    while pending:
        g = pending.pop()
        a,b,c,d = g
        for t in (-2, 2):
            for product_ in ((a,a*t+b,c,c*t+d), (a+b*t,b,c+d*t,d)):
                h = tuple(x % prime for x in product_)
                graph.add_edge(g,h)
                if h not in seen:
                    seen.add(h)
                    pending.append(h)
    return nx.convert_node_labels_to_integers(graph)


def euler_rows(host, rng):
    if not nx.is_connected(host) or any(d != 4 for _,d in host.degree()):
        raise ValueError("a connected simple four-regular host is required")
    pivots = {v:i+1 for i,v in enumerate(host)}
    tour = list(nx.eulerian_circuit(host))
    fresh = len(host) + len(tour) + 1
    core = {p: [] for p in pivots.values()}
    for j,(v,_) in enumerate(tour):
        p = pivots[v]
        a = len(host) + 1 + (j-1) % len(tour)
        b = len(host) + 1 + j
        flip = rng.randrange(2)
        # Equal raw bits satisfy every requested active difference except one.
        core[p].append((p, -a if flip else a, -b if flip ^ (j != 0) else b))
    rows = []
    for p, original in core.items():
        assert len(original) == 2
        rows.extend(original)
        for j in range(2, 30):
            rows.append((p if j<15 else -p, fresh*rng.choice((-1,1)), (fresh+1)*rng.choice((-1,1))))
            fresh += 2
    return rows, set(core)


def euler_controls(rng):
    reports = []
    projective = [v for v in product(range(3), repeat=3) if next((x for x in v if x), 0) == 1]
    plane = nx.Graph()
    plane.add_edges_from((i, len(projective)+j) for i, u in enumerate(projective)
                         for j, v in enumerate(projective) if sum(x*y for x,y in zip(u,v)) % 3 == 0)
    for host in (plane, cayley_host(5), cayley_host(7)):
        rows, pivots = euler_rows(host, rng)
        assert odd_literal_word(rows) is None
        word, count, budget, bias, good = block_word(rows, pivots)
        assert count == budget == literal_score(rows, word) == 0 and set(bias.values()) == {-1}
        groups = role_rows(rows,pivots)
        for j in range(3):
            chosen = rng.sample(sorted(pivots), j)
            pins = {p:rng.randrange(2) for p in chosen}
            centers, fair = conditioned_gram(groups, pins)
            assert sum(abs(b) for b in centers.values()) == j
            for row in rng.sample(rows, 60):
                p,a,b = row
                law = local_law(row, centers[abs(p)], fair.inner(abs(a),abs(b)))
                assert all(not w or (sum(key)+sum(v<0 for v in row)) % 2 for key,w in law.items())
        reports.append((len(host), int(nx.girth(host)), len(rows), len(set(r for r,_ in good.axes.values()))))
    return reports


def transcript_controls(rng):
    count = 8
    rows = ring_rows(count, rng)
    groups = role_rows(rows, set(range(1, count+1)))
    assert girth([tuple(map(abs, row)) for row in rows]) == 4*count
    entries = tables = 0
    for _ in range(72):
        order = rng.sample(sorted(groups), 4)
        depth = rng.randrange(4)
        pins = {p: rng.randrange(2) for p in order[:depth]}
        p = order[depth]
        bias, parent = conditioned_gram(groups, pins)
        children = [conditioned_gram(groups, pins | {p:z}) for z in (0,1)]
        assert all(bias[u] * 2 == children[0][0][u] + children[1][0][u] for u in groups)
        probes = rng.sample(list(parent.axes), 14) + [abs(v) for row in groups[p][:4] for v in row[1:]]
        for i, j in product(probes, repeat=2):
            assert 2*parent.inner(i,j) == sum(g.inner(i,j) for _,g in children)
            entries += 1
        for row in groups[p] + rng.sample(rows, 8):
            r, a, b = row
            old = local_law(row, bias[abs(r)], parent.inner(abs(a),abs(b)))
            new = [local_law(row, bias2[abs(r)], g.inner(abs(a),abs(b))) for bias2,g in children]
            assert all(2*w == new[0][key] + new[1][key] for key,w in old.items())
            assert all(not w or (sum(key) + sum(v < 0 for v in row)) % 2 for key,w in old.items())
            tables += 1
    return entries, tables, 4*count


def repeated_cycle(q):
    groups = {j: [] for j in range(1, q+1)}
    for i in range(2*q):
        p = 1+i%q
        a, b = 1+q+i, 1+q+(i+1)%(2*q)
        # The XOR of all row constants is one. Every variable appears twice.
        groups[p].append((p, a, -b if i == 0 else b))
    return groups


def mixed_control(q, level, rng):
    groups = repeated_cycle(q)
    sites = list(range(q+1, 3*q+1))
    masks = [mask for mask in range(1<<q) if mask.bit_count() <= 2*level]
    small = [mask for mask in masks if mask.bit_count() <= level]
    graph = nx.Graph()
    graph.add_nodes_from(product(masks, sites))
    for mask in masks:
        for pivot, rows in groups.items():
            other = mask ^ (1 << (pivot-1))
            if other.bit_count() > 2*level:
                continue
            for p,a,b in rows:
                graph.add_edge((mask,abs(a)), (other,abs(b)), bit=opposition(a,b) ^ (p<0))
    assert nx.is_forest(graph)
    lifted = AxisGram(graph)
    seen = {}
    entries = 0
    for s, t in product(small, repeat=2):
        for u, v in product(sites, repeat=2):
            key = s^t, min(u, v), max(u, v)
            value = lifted.inner((s,u), (t,v))
            assert seen.setdefault(key, value) == value
            entries += 1
    def subset(mask):
        return tuple(i+1 for i in range(q) if mask >> i & 1)
    for mask, u, v in rng.sample(list(seen), min(len(seen), 4096)):
        assert mixed_entry(groups, subset(mask), u, v) == seen[mask,u,v]
    multipliers = 0
    for mask in masks:
        for rows in groups.values():
            for p,a,b in rows:
                value = mixed_entry(groups, subset(mask), abs(a), abs(b))
                sign = 1-2*(opposition(a,b) ^ (p<0))
                assert value == sign * (mask == 1<<(abs(p)-1))
                multipliers += 1
    conditional = 0
    for _ in range(64):
        selected = rng.sample(sorted(groups), level)
        pins = {p:rng.randrange(2) for p in selected}
        _, pinned = conditioned_gram(groups, pins)
        for i,j in product(sites, repeat=2):
            coefficient = 0
            for size in range(len(pins)+1):
                for chosen in combinations(pins,size):
                    mask = sum(1<<(p-1) for p in chosen)
                    coefficient += (-1)**sum(pins[p] for p in chosen) * seen[mask,min(i,j),max(i,j)]
            assert coefficient == pinned.inner(i,j)
            conditional += 1
    assert sum(opposition(a,b) ^ (p<0) for rows in groups.values() for p,a,b in rows) % 2
    return len(graph), entries, multipliers, conditional


def biased_ring(rng):
    p = 96
    source = ring_rows(p, rng)
    groups = role_rows(source, set(range(1, p+1)))
    sides = matching_sides(source, set(groups))
    assert not pair_clauses(sides)
    good = block_gram(groups)
    _, fair = conditioned_gram(groups, {})
    zero = sum(fair.inner(abs(a),abs(b)) != 0 for _,a,b in source)
    assert not zero
    reports = []
    for theta in (0, .25, .5, 1):
        scores = []
        for _ in range(12):
            shared = {root:rng.gauss(0,1) for root in sorted({r for r, _ in good.axes.values()})}
            ext = {v:int(sqrt(theta)*(1-2*bit)*shared[root] + sqrt(1-theta)*rng.gauss(0,1)<0)
                   for v,(root,bit) in good.axes.items()}
            fixed = ext | dict.fromkeys(groups,0)
            optimized = optimal_word(source, ext)
            scores.append((literal_score(source,fixed), literal_score(source,optimized)))
        predicted = acos(theta)/(4*pi)
        assert (predicted < 3/32) == (theta > cos(3*pi/8))
        if theta == 1:
            assert max(x for x,_ in scores) == 0
        reports.append((theta, round(predicted,8), sum(x for x,_ in scores), sum(y for _,y in scores)))
    mu = common_price(15,F(1,4))
    assert mu > F(3,32) and abs(sin(3*pi/16)**2 - (1-cos(3*pi/8))/2) < 1e-15
    return len(source), reports, str(mu)


if __name__ == "__main__":
    print("Exact complementary local laws and comparison with raw four-atom mixtures", local_controls())
    print("Prior pair scores, block scores, budgets, biases and both shuffled printers",
          coupled_and_printed(Random(8724)))
    print("Infeasible individual cuts, exact common mixture, bias, budget and score",
          dictionary_control(Random(19729)))
    print("Euler hosts, host girths, globally inconsistent odd row counts and exterior axes",
          euler_controls(Random(19757)))
    print("Conditioned Gram entries, literal marginals and full old incidence girth",
          transcript_controls(Random(18725)))
    print("Signed lift states, mixed Gram entries, odd multipliers and conditional entries",
          [mixed_control(q,k,Random(q)) for q,k in ((5,1),(9,2))])
    print("Girth-growing ring with four input-computed biases", biased_ring(Random(62654)))
