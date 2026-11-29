"""Literal masses, signed conditionals, pinned trees and complete private-leaf draws."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from native_heat_bath_with_unbounded_source_degree import NativeSourceHeatBath
from native_sampling_after_summing_private_leaves import BITS, COLD, CoreForest, LeafDeletion, PrivateLeafLaw
from sampler_local_views import mgg_edges
from signed_path_thermal_query_threshold import binomial, proposal_counts
from winding_at_signed_five_row_junctions import TRIPLES, difference_weights, helper_weights


def words(names):
    for bits in product(BITS, repeat=len(names)):
        yield dict(zip(names, bits))


def full_atom(law, word):
    core = {v: word[v] for v in law.ports}
    mass = law.weight(core) / 2
    cursor = max(abs(v) for row in law.clauses for v in row) + 1
    root = word[cursor]
    for row, (u, v, leaf) in zip(law.clauses, law.edges):
        j = (word[abs(u)] ^ (u < 0)) + (word[abs(v)] ^ (v < 0))
        truth = tuple(word[abs(lit)] ^ (lit < 0) for lit in row)
        if abs(leaf) not in law.pins:
            mass *= law.h[sum(truth)] / law.g[j]
        previous = root
        differences = []
        for a in truth:
            nxt, right, helper = (word[cursor+i] for i in (1, 2, 3))
            difference = previous ^ nxt
            differences.append(difference)
            weights = helper_weights(a, difference, law.t)
            mass *= weights[2*right+helper] / sum(weights)
            cursor += 3
            if law.decorated:
                cursor += 1
                decorations = [law.t**(previous == nxt == y) for y in BITS]
                mass *= decorations[word[cursor]] / sum(decorations)
            previous = nxt
        weights = difference_weights(truth, law.t, law.decorated)
        mass *= weights[TRIPLES.index(tuple(differences))] / (2 * sum(weights))
        cursor += 1
    _, last, blocks = print_native(law.clauses, law.decorated)
    assert set(word) == {abs(v) for block in blocks for row in block for v in row}
    assert last == cursor
    assert all(word[v] == b for v, b in law.pins.items())
    encoded = sum(b << (v-1) for v, b in word.items())
    assert mass == law.t**loss(literal_masks([row for block in blocks for row in block]), encoded)


def summed_literals(decorated):
    row = (-1, 2, -3)
    law = PrivateLeafLaw([row], decorated)
    _, last, blocks = print_native([row], decorated)
    masks = literal_masks(blocks[0])
    hist = defaultdict(Counter)
    for word in range(1 << last):
        hist[word & 3][loss(masks, word)] += 1
    for pair, scores in hist.items():
        assert law.weight({1: pair & 1, 2: pair >> 1}) == sum(n*COLD**i for i, n in scores.items())
    return 1 << last


def local_controls(decorated, rng):
    rows = ((-1, 2, 5), (2, -3, -6), (-4, 3, 7), (4, 1, -8), (-1, 2, -9))
    conditionals = atoms = bounds = full = 0
    for t in (COLD, F(3, 8)):
        for pins in ({}, {1: 0}, {2: 1, 4: 0}, {j: j % 2 for j in range(1, 5)}):
            law = PrivateLeafLaw(rows, decorated, pins, t)
            all_words = list(words(law.ports))
            weights = [law.weight(word) for word in all_words]
            z = sum(weights)
            deletion = LeafDeletion(law)
            assert deletion.partition(F(1, 10**8)) == z
            for free, weight in zip(all_words, weights):
                sources = pins | free
                raw_sum = 0
                for leaves in words(tuple(abs(edge[2]) for edge in law.edges)):
                    raw = sources | leaves
                    raw_sum += prod(law.h[sum(raw[abs(a)] ^ (a < 0) for a in row)] for row in rows)
                assert raw_sum * (1 << (len(rows)+1)) == weight
                assert deletion.word_probability(len(law.ports), free)[1] == weight / z
                atoms += 1
                for v in law.ports:
                    flipped = free | {v: 1-free[v]}
                    one = (weight if free[v] else law.weight(flipped)) / (weight + law.weight(flipped))
                    k = sum(sources[w] == b for w, b in law.bath_edges[v])
                    assert law.cuts[v][k] == one
                    conditionals += 1
            for v in law.ports:
                ns = tuple(law.neighbors[v])
                for unknown in product((None, 0, 1), repeat=len(ns)):
                    partial = pins | dict(zip(ns, unknown))
                    for rank in range(len(law.cuts[v])+1):
                        state = dict(partial)
                        law.update(state, v, rank)
                        for fill in words(tuple(w for w in ns if state[w] is None)):
                            completed = partial | fill
                            count = sum(completed[w] == b for w, b in law.bath_edges[v])
                            assert state[v] in (None, int(rank <= count))
                            bounds += 1
            for sampler in (law, deletion):
                full_atom(law, sampler.sample(rng))
                full += 1
    return conditionals, atoms, bounds, full


def truncated_cycle(decorated, rng):
    n = 8
    rows = tuple((i+1, -(1+(i+1) % n), (-1)**i * (n+i+1)) for i in range(n))
    law = PrivateLeafLaw(rows, decorated)
    counter = LeafDeletion(law)
    depth = counter.depth(F(1, 8))
    assert 0 < depth < n-1
    weights = [law.weight(word) for word in words(law.ports)]
    z = sum(weights)
    estimate = law.relative_partition(F(1, 4))
    assert 3*z/4 <= estimate <= 5*z/4
    changed = 0
    for index in range(0, 1 << n, 9):
        word = dict(zip(law.ports, map(int, f"{index:0{n}b}")))
        mass = counter.word_probability(depth, word)[1]
        ratio = mass * z / weights[index]
        changed += ratio != 1
        assert F(5, 6) <= ratio <= F(6, 5)
        assert weights[index] <= 2*estimate*mass
    assert changed > 0
    full_atom(law, counter.sample(rng))
    return depth, changed


def doubled_tree_rows(d, radius, copies=1):
    """Complete tree balls to a connected d-regular bipartite graph with a common leaf cycle."""
    edges, roots, shells, children = [], [], [], {}
    next_site = 1
    for _ in range(2*copies):
        root = next_site
        next_site += 1
        roots.append(root)
        frontier = [root]
        for level in range(radius):
            new = []
            for parent in frontier:
                kids = tuple(range(next_site, next_site + d - int(level != 0)))
                next_site += len(kids)
                children[parent] = kids
                edges.extend((parent, v) for v in kids)
                new.extend(kids)
            frontier = new
        shells.append(tuple(frontier))
    left = sum(shells[:copies], ())
    right = sum(shells[copies:], ())
    for i, v in enumerate(left):
        edges.extend((v, right[(i+j) % len(right)]) for j in range(d-1))
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    adjacency = defaultdict(list)
    for i, (v, w) in enumerate(edges):
        adjacency[v].append((w, i))
        adjacency[w].append((v, i))
    assert all(len(row) == d for row in adjacency.values())
    # Consecutive edges of an even Euler circuit alternate between ++ and --.
    used, circuit, trail = set(), [], [(roots[0], None)]
    while trail:
        v, incoming = trail[-1]
        if not adjacency[v]:
            trail.pop()
            if incoming is not None:
                circuit.append(incoming)
        else:
            w, i = adjacency[v].pop()
            if i not in used:
                used.add(i)
                trail.append((w, i))
    assert len(circuit) == len(edges) and len(circuit) % 2 == 0
    signs = {edge: (-1)**i for i, edge in enumerate(circuit)}
    rows = tuple((signs[i]*v, signs[i]*w, next_site+i) for i, (v, w) in enumerate(edges))
    balance = Counter()
    for u, v, _ in rows:
        for lit in (u, v):
            balance[abs(lit)] += 1 if lit > 0 else -1
    assert all(b == 0 for b in balance.values())
    return rows, roots, shells, children


def pinned_root(law, root, children):
    """Outward dyadic probability intervals by summing the original signed edge tables."""
    scale = 1 << 48

    def visit(v):
        if v in law.pins:
            p = F(law.pins[v])
            return p, p
        low = high = F(1)
        for w in children[v]:
            a, b = visit(w)
            if w in law.pins:
                # The factor can be read directly even when absorbed into a unary.
                pair = signed[v, w]
            else:
                pair = law.neighbors[v][w]
            def ratio(p):
                return (pair[1][0]*(1-p) + pair[1][1]*p) / (pair[0][0]*(1-p) + pair[0][1]*p)
            endpoints = (ratio(a), ratio(b))
            low *= min(endpoints)
            high *= max(endpoints)
        return F((scale*low) // (1+low), scale), F(-((-scale*high) // (1+high)), scale)

    signed = {}
    for u, v, _ in law.edges:
        if abs(v) in law.pins and abs(u) in children:
            signed[abs(u), abs(v)] = tuple(tuple(law.g[(a ^ (u < 0)) + (b ^ (v < 0))]
                                                 for b in BITS) for a in BITS)
    return visit(root)


def boundary_controls(decorated):
    d = 14 if decorated else 10
    theta_low = F(794 if decorated else 1157, 10000)
    gap = F(1, 4)
    assert (1+theta_low*gap)**(d-1)*(1-gap) > (1-theta_low*gap)**(d-1)*(1+gap)
    surfaces = []
    for radius in (1, 2):
        rows, roots, shells, children = doubled_tree_rows(d, radius, 2)
        results = []
        for target in BITS:
            pins = {v: (target ^ (radius % 2)) for shell in shells for v in shell}
            law = PrivateLeafLaw(rows, decorated, pins)
            assert (1-theta_low)**2 > law.cross * (1+theta_low)**2
            assert law.contracts(d-2) and not law.contracts(d-1)
            try:
                LeafDeletion(law)
            except ValueError:
                pass
            else:
                raise AssertionError("unbounded-degree certificate accepted a supercritical bond")
            results.append([pinned_root(law, root, children) for root in roots])
        for (a, b), (c, e) in zip(*results):
            assert c-b > gap and a <= 1-c and b >= 1-e
        surfaces.append((len(rows), float(results[1][0][0]-results[0][0][1])))
    return surfaces


def limiting_root(law, d):
    """Certified enclosure of the positive fixed point followed by the full root update."""
    cross, scale = law.cross, 1 << 64
    raw = isqrt(cross.numerator*scale**2 // cross.denominator)
    theta = (F(scale-raw-1, scale+raw+1), F(scale-raw, scale+raw))

    def response(s, x, children):
        a, b = (1+s*x)**children, (1-s*x)**children
        return (a-b)/(a+b)

    endpoints = []
    for i, s in enumerate(theta):
        low, high = F(1, 4), F(1)
        assert response(s, low, d-1) > low and response(s, high, d-1) < high
        for _ in range(47):
            mid = (low+high)/2
            if response(s, mid, d-1) > mid:
                low = mid
            else:
                high = mid
        endpoints.append(response(s, (low, high)[i], d))
    assert 0 < endpoints[1]-endpoints[0] < F(1, 10**13)
    return tuple(x*10**12 // 1 for x in endpoints)


def staged_roots(decorated, rng):
    d, k = (14 if decorated else 10), 3
    rows, roots, shells, _ = doubled_tree_rows(d, 1, k)
    error = None
    checks = 0
    for signs in product(BITS, repeat=k):
        pins = {v: 1-bit for bit, shell in zip(signs+(0,)*k, shells) for v in shell}
        law = PrivateLeafLaw(rows, decorated, pins)
        forest = CoreForest(law)
        probabilities = [forest.one(v, 0) for v in roots[:k]]
        if error is None:
            error = probabilities[0]
        assert probabilities == [1-error if sign else error for sign in signs]
        for unread in range(k+1):
            q = proposal_counts(k, unread)
            direct = 0
            for values in product(BITS, repeat=k):
                j = sum(a != b for a, b in zip(values, signs))
                native = prod(p if bit else 1-p for bit, p in zip(values, probabilities))
                direct += native**2*comb(k, j)/q[j]
                checks += 1
            assert direct == sum(p**2/qj for p, qj in zip(binomial(k, error), q))
            if unread == k:
                assert direct == (1+(1-2*error)**2)**k
    # Reverse the declared root reports and still draw the exact remaining microscopic word.
    small_rows, small_roots, small_shells, _ = doubled_tree_rows(d, 1)
    pins = {v: i for i, shell in enumerate(small_shells) for v in shell}
    pinned = PrivateLeafLaw(small_rows, decorated, pins | {small_roots[0]: 0})
    full_atom(pinned, CoreForest(pinned).sample(rng))
    enclosure = limiting_root(law, d)
    floor = 327431149072 if decorated else 377543561305
    assert enclosure == (floor, floor)
    cold_reference = F(8, 11) if decorated else F(76, 121)
    assert abs(law.cross-cold_reference) < F(1, 1 << 240)
    return checks, enclosure


def adaptive_switch_controls():
    k = 5
    checked = 0
    for seed, budget in product(range(12), range(4)):
        agreements = Counter()
        for signs in product(BITS, repeat=k):
            seen = {}
            mark = seed
            for turn in range(budget):
                remaining = [j for j in range(k) if j not in seen]
                j = remaining[mark % len(remaining)]
                seen[j] = signs[j]
                mark = 3*mark + signs[j] + turn
            reports = tuple(seen.get(j, (mark >> (j % 3)) & 1) for j in range(k))
            agreements[sum(a == b for a, b in zip(signs, reports))] += 1
            checked += 1
        assert agreements == {budget+i: (1 << budget)*comb(k-budget, i) for i in range(k-budget+1)}
    return checked


def expander_draws(decorated, rng):
    sizes = []
    for side in (3, 5, 8):
        n = side**2
        edges = mgg_edges(side)
        if decorated and side == 8:
            edges += [(v, (v+step) % n) for step in (1, 3) for v in range(n)]
        rows = tuple((v+1, -w-1, (-1)**j * (n+j+1)) for j, (v, w) in enumerate(edges))
        balance = Counter()
        for u, v, _ in rows:
            balance[u] += 1
            balance[-v] -= 1
        assert all(x == 0 for x in balance.values())
        law = PrivateLeafLaw(rows, decorated)
        assert law.contracts(law.degree) and law.degree <= (12 if decorated else 8)
        prior_reads = NativeSourceHeatBath(rows, decorated).mean_reads()
        assert prior_reads > 11
        draw = law.sample(rng)
        _, last, blocks = print_native(rows, decorated)
        assert len(draw) == last
        # A pinned trace of this same signed expander permits independent exact summation.
        pinned = PrivateLeafLaw(rows, decorated, {v: draw[v] for v in range(5, n+1)})
        z = sum(pinned.weight(word) for word in words(pinned.ports))
        assert pinned.relative_partition(F(1, 10**10)) == z
        if side == 3:
            assert law.relative_partition(F(1, 4)) == sum(law.weight(word) for word in words(law.ports))
        sizes.append((side, law.degree, len(rows), last, sum(map(len, blocks)), prior_reads // 1))
    # At the extra admissible degree the public dispatcher takes the exact deletion race.
    degree = 13 if decorated else 9
    rows = tuple((1 if j % 3 else -1, (-1)**j*2, 3+j) for j in range(degree))
    law = PrivateLeafLaw(rows, decorated)
    assert not law.contracts(degree) and law.contracts(degree-1)
    assert law.relative_partition(F(1, 100)) == sum(law.weight(word) for word in words(law.ports))
    full_atom(law, law.sample(rng))
    return sizes


def main():
    rng = Random(211629)
    for decorated in (False, True):
        print("decorated", decorated, "literal native assignments", summed_literals(decorated))
        print("exact bath odds, leaf sums, bounding-map fillings, microscopic atoms",
              local_controls(decorated, rng))
        print("truncation depth and changed certified scores", truncated_cycle(decorated, rng))
        print("signed doubled-tree clauses and lower root differences", boundary_controls(decorated))
        print("native root layer prices and limiting magnetization trillionth floors",
              staged_roots(decorated, rng))
        print("expander side, degree, old clauses, full bits, printed clauses, old read floor",
              expander_draws(decorated, rng))
    print("adaptive shell transcripts", adaptive_switch_controls())


if __name__ == "__main__":
    main()
