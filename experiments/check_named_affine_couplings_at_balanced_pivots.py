"""Literal, geometric and probability checks for consistent opposite-row couplings."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, count, permutations, product
from math import comb, gcd
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from fourier_coordinates_of_the_summed_pivot_loss import bits, coordinates
from high_girth_tables_for_balanced_pivot_sources import powered_slots, sample_table
from named_affine_couplings_at_opposite_pivot_rows import (
    NamedPairLaw, fair_star_price, four_bit_price, paired_physical_word,
    transport, uniform_section,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def exact_local():
    tested = 0
    for labels in product(range(4), repeat=4):
        # Two free bits with arbitrary, possibly dependent linear forms at the four sites.
        _, rep = coordinates(labels)
        for offset in range(16):
            steps = [0, 0, 0]
            for x in range(4):
                word = offset ^ sum(((a & x).bit_count() % 2) << j for j, a in enumerate(labels))
                a, b = (word & 3) == 0, (word >> 2) == 0
                steps[0] += 4 * int(b and not a)
                steps[1] += 4 * int(a and not b)
                steps[2] += 4 * (int(a) + int(b))
                tested += 1
            assert tuple(steps) == four_bit_price(tuple(rep[a] for a in labels), offset)
    prior = [fair_star_price(j) for j in range(16)]
    mass = lambda n, j: Q(comb(n, j) * 3**(n-j), 4**n)
    base = sum(min(i, j) * mass(15, i) * mass(15, j)
               for i, j in product(range(16), repeat=2)) / 30
    gain = sum(mass(14, j)**2 for j in range(15)) / 480
    assert prior[0] == base and prior[1] == base - gain and prior[1] < Q(3, 32) < base
    assert all(a > b for a, b in zip(prior, prior[1:]))
    assert prior[-1] == Q(1, 8) - Q(comb(30, 15), 4 * 4**15)
    for k in range(1, 6):
        # Literal four-bit tables in a small star, with one opposed pair.
        p = [(a, b, c, d) for a, b, c, d in product((0, 1), repeat=4) if a ^ b ^ c ^ d]
        expected = Q(0)
        for a, b, c, d in p:
            for i, j in product(range(k), repeat=2):
                expected += (min(int(not (a or b)) + i, int(not (c or d)) + j)
                             * mass(k - 1, i) * mass(k - 1, j) / len(p))
        assert expected == 2 * k * fair_star_price(1, k)
    return tested, float(base), float(prior[1]), float((base-Q(3, 32))/gain)


def odd_certificates(q, base_pairs):
    """Four differences along the four field directions cancel all exterior columns."""
    certificates = []
    for first in range(0, base_pairs, 2):
        points = {(0, 0)}
        for slope in range(2*first, 2*first + 4):
            points ^= {((x-slope) % q, y+1) for x, y in points}
        assert points and max(y for _, y in points) <= 4
        certificates.append({(x, y, slot) for x, y in points for slot in (first, first+1)})
    return certificates


def signed_cycle(order, vertices, start_site, start_bit, parities):
    edges = {}
    at = vertices.index(start_site)
    phase = start_bit
    for step in range(len(order)):
        i = (at + step) % len(order)
        j = (i + 1) % len(order)
        end = phase ^ 1 ^ parities[order[i]]
        edges[order[i]] = ((-1 if not phase else 1) * vertices[i],
                           (-1 if end else 1) * vertices[j])
        phase = end
    return edges


def two_cacti(fresh):
    lengths = (12, 16, 16, 17)
    root = next(fresh)
    red, blue = {}, {}
    ports = []
    specs = []
    offset = 0
    for n in lengths:
        shift = next(j for j in range(3, n-1) if gcd(j, n) == 1)
        order = [offset + (i*shift) % n for i in range(n)]
        vs = [next(fresh) for _ in range(n)]
        # Attach away from the two labels incident to the common red root.
        safe = [i for i in range(n) if {order[i-1], order[i]}.isdisjoint({offset, offset+n-1})]
        left, right = safe[:2]
        if ports:
            vs[left] = ports[-1]
        ports.append(vs[right])
        specs.append((order, vs, left))
        offset += n
    offset = 0
    for j, (n, (order, vs, left)) in enumerate(zip(lengths, specs)):
        labels = list(range(offset, offset + n))
        parities = {label: int(label != labels[-1]) for label in labels}
        red.update(signed_cycle(labels, [root] + [next(fresh) for _ in range(n-1)],
                                root, int(j == 1), parities))
        start = ports[0] if j < 2 else vs[left]
        blue.update(signed_cycle(order, vs, start, int(j == 1),
                                 {label: 1 ^ v for label, v in parities.items()}))
        offset += n
    return red, blue


def cactus_tile(seed=1):
    q, layers, half = 61, 5, 15
    fresh = count(q*layers + 1)
    rng = Random(seed)
    sites = {(j, v): next(fresh) for j in range(56) for v in range(q)}
    ports = [sites[2*j, 0] for j in range(4)]
    rows = []
    plant = {v: 0 for v in sites.values()}
    checks = odd_certificates(q, 28)
    rhs = {(x, y, j): rng.randrange(2) for x in range(q) for y in range(layers)
           for j in range(28)}
    for group in checks:
        if not sum(rhs[t] for t in group) % 2:
            rhs[min(group)] ^= 1
    base_indices = {}
    for y in range(layers):
        red, blue = two_cacti(fresh)
        for links in (red, blue):
            edge_sites = {abs(v) for pair in links.values() for v in pair}
            assert named_two_sat(edge_sites, list(links.values())) is None
        for x in range(q):
            p = 1 + y*q + x
            a, b = red[x]
            c, d = blue[x]
            rows.extend(((p, a, b), (-p, c, d)))
            for v in (a, b, c, d):
                plant[abs(v)] = 0
            plant[p] = int(a > 0 and b > 0)
            for slot in range(28):
                pivot = p if slot < half-1 else -p
                parity = 1 ^ rhs[x, y, slot] ^ (pivot < 0)
                allowed = [(u, v) for u, v in product((0, 1), repeat=2)
                           if u ^ v == parity and (u or v or (plant[p] ^ (pivot < 0)))]
                u, v = rng.choice(allowed)
                i = 2*slot
                left = sites[i, (x+i*y) % q]
                right = sites[i+1, (x+(i+1)*y) % q]
                base_indices[x, y, slot] = len(rows)
                rows.append((pivot, -left if u else left, -right if v else right))
    used = set()
    for group in checks:
        ids = {base_indices[t] for t in group}
        assert not ids & used
        used |= ids
        occurrences = Counter(abs(v) for i in ids for v in rows[i])
        assert all(n % 2 == 0 for n in occurrences.values())
        assert sum(1 ^ (sum(v < 0 for v in rows[i]) % 2) for i in ids) % 2
    assert literal_score(rows, plant) == 0
    return rows, plant, ports, len(checks)


def torus_tiles(side):
    if side < 4 or side % 2:
        raise ValueError("use an even square torus of side at least four")
    tile, plant, ports, checks = cactus_tile()
    stride = max(plant)
    replace = {}
    for i, j in product(range(side), repeat=2):
        cell = i * side + j
        for label, other in ((j % 2, i*side + (j+1) % side),
                             (2 + i % 2, ((i+1) % side)*side + j)):
            replace[other*stride + ports[label]] = cell*stride + ports[label]
    rows = []
    for cell in range(side*side):
        for clause in tile:
            word = []
            for v in clause:
                name = cell*stride + abs(v)
                word.append((-1 if v < 0 else 1)*replace.get(name, name))
            rows.append(tuple(word))
    return rows, checks * side*side


def named_controls():
    rows, plant, _, checks = cactus_tile()
    rng = Random(6401)
    seen = set()
    star = defaultdict(list)
    for p, a, b in rows:
        star[abs(p)].append((p, a, b))
    for local in star.values():
        for p, a, b in local:
            if p > 0:
                for n, c, d in local:
                    if n < 0:
                        scope = tuple(sorted(map(abs, (a, b, c, d))))
                        assert scope not in seen
                        seen.add(scope)
    shuffled, _ = transformed(rows, rng)
    law = NamedPairLaw(shuffled)
    assert min(law.coverage.values()) >= 1
    bound = law.starting_loss()
    assert bound <= len(rows) * fair_star_price(1) < Q(3, 32) * len(rows)
    out, word = law.word()
    assert literal_score(shuffled, word) == out <= bound
    draws = [law.word(rng)[0] for _ in range(16)]
    native = []
    for decorated in (False, True):
        printed = [r for part in print_native(rows, decorated)[2] for r in part]
        received, _ = transformed(printed, rng)
        cost, complete, inferred = paired_physical_word(received)
        assert min(inferred.coverage.values()) >= 1
        assert literal_score(received, complete) == cost <= inferred.starting_loss()
        native.append((len(received), cost))
    return len(rows), len(seen), checks, sorted(Counter(law.coverage.values()).items()), float(bound), out, draws, native


def affine_character_controls():
    rng = Random(1510)
    counts = bonds = 0
    # Enumerate all edge bijections between two connected four-vertex graphs.
    graphs = [nx.cycle_graph(4), nx.complete_graph(4), nx.path_graph(4)]
    for left in graphs:
        edges = list(left.edges())
        for order in permutations(edges):
            linear_ports = all(not (set(edges[i]) & set(edges[j]) and set(order[i]) & set(order[j]))
                               for i, j in combinations(range(len(edges)), 2))
            pairs = [((1<<a) ^ (1<<b), (1<<u) ^ (1<<v))
                     for (a, b), (u, v) in zip(edges, order)]
            section = uniform_section([(r ^ (s << 4), 0) for r, s in pairs], 8)
            forms = section[0]
            uniform = all(len(coordinates([r for r, _ in side])[0]) == 4
                          for side in (forms[:4], forms[4:]))
            even_left = {mask for mask in range(1 << len(edges))
                         if all(sum(v in edges[i] for i in bits(mask)) % 2 == 0 for v in range(4))}
            even_right = {mask for mask in range(1 << len(edges))
                          if all(sum(v in order[i] for i in bits(mask)) % 2 == 0 for v in range(4))}
            assert uniform == (even_left == even_right)
            if nx.node_connectivity(left) >= 3 and uniform:
                assert not linear_ports
                bonds += 1
            counts += 1
    # Bias of all three local nonconstant characters under arbitrary full marginal affine joins.
    char_checks = 0
    for _ in range(80):
        n = 5
        right = []
        for j in range(n):
            right.append((1 << j) | rng.randrange(1 << j))
        rng.shuffle(right)
        for a, b in combinations(range(n), 2):
            leftset = {1 << a, 1 << b, (1 << a) ^ (1 << b)}
            for i, j in combinations(range(n), 2):
                rightset = {right[i], right[j], right[i] ^ right[j]}
                signatures = [1<<a, 1<<b, right[i], right[j]]
                val = Counter(tuple((x&r).bit_count() % 2 for r in signatures) for x in range(32))
                assert (len(val) == 16) == leftset.isdisjoint(rightset)
                char_checks += 1
    return counts, bonds, char_checks


def translated_cycles():
    checked = positive = 0
    for offset in range(16):
        rows = []
        for i in range(4):
            p = i + 9
            j = (0, 2, 1, 3)[i]
            a = 5+j if (offset >> i) & 1 else -(5+j)
            rows.extend(((p, 1+i, 1+(i+1) % 4), (-p, a, 5+(j+1) % 4),
                         (p, 13+4*i, 14+4*i), (-p, 15+4*i, 16+4*i)))
        model = ExteriorComponents(rows, half=2)
        section = transport(model, -1, -5)
        exact = set()
        for x in product((0, 1), repeat=8):
            if all(x[r[1]-1] ^ x[r[2]-1] ^ x[abs(t[1])-1] ^ x[t[2]-1] ^ int(t[1] < 0)
                   for r,t in zip(rows[::4], rows[1::4])):
                exact.add(x)
            checked += 1
        assert bool(exact) == (section is not None) == (offset.bit_count() % 2 == 0)
        if section is not None:
            forms, dimension = section
            emitted = {tuple(((forms[v][0] & z).bit_count() % 2) ^ forms[v][1] for v in range(1,9))
                       for z in range(1 << dimension)}
            assert emitted == exact
            for side in (slice(4), slice(4,8)):
                assert set(Counter(x[side] for x in emitted).values()) == {len(emitted)//16}
            positive += 1
    return checked, positive


def hash_controls():
    # Pricing equality by a random sign on groups, before and after an actual cloud walk.
    rng = Random(431)
    tests = 0
    for n in (2, 3, 4):
        weights = powered_slots(2, 0, n)
        layers = [[rng.sample(range(4), 4) for _ in range(2)] for _ in range(2)]
        table = sample_table([layers])
        for _ in range(64):
            block = [[rng.randrange(4) for _ in range(4)] for _ in range(2)]
            cases = [(x, y, Q(wx*wy, 16**(2*n))) for x, wx in weights.items()
                     for y, wy in weights.items()]
            cases += [(x, y, Q(1,len(table[0]))) for x, y in table[0]]
            for atoms in (cases[:len(weights)**2], cases[len(weights)**2:]):
                direct = sum(w for x, y, w in atoms if block[0][x] == block[1][y])
                signed = Q(0)
                for signs in product((-1, 1), repeat=4):
                    signed += sum(w * signs[block[0][x]] * signs[block[1][y]]
                                  for x, y, w in atoms) / 16
                assert signed == direct
                tests += len(atoms)
    eta = Q(1, 2**25)
    collision = 50000 * eta/(1-eta) + (4*435 + 19)*eta
    price = fair_star_price(0) * (1-collision)
    assert price - Q(3, 32) > Q(9158, 10**9)
    assert fair_star_price(0) * (1-3000*eta) > Q(3, 32)
    return tests, float(collision), float(price)


def seed_controls():
    """Test overlapping seed lists through the two clone maps and conditioned token lists."""
    rng = Random(3151)
    colors = range(4)
    character_signs = tuple(product((-1, 1), repeat=len(colors)))
    walk_cases = hash_cases = 0
    for steps in (1, 2, 4):
        walks = [powered_slots(2, x, steps) for x in range(4)]
        denom = 16**steps
        layers = [[rng.sample(range(4), 4) for _ in range(2)] for _ in range(3)]
        table, = sample_table([layers])
        for size in (1, 2, 3):
            tags = [[tuple(rng.sample(colors, size)) for _ in range(4)] for _ in range(2)]
            for atoms in (table, tuple(product(range(4), repeat=2))):
                direct = sum(len(set(tags[0][x]) & set(tags[1][y])) for x, y in atoms)
                hashed = sum(sum(sign[i] for i in tags[0][x]) * sum(sign[j] for j in tags[1][y])
                             for sign in character_signs for x, y in atoms)
                assert hashed == len(character_signs) * direct
                hash_cases += len(atoms) * len(character_signs)
            means = [[Q(sum(label in tags[side][x] for x in range(4)), 4)
                      for label in colors] for side in (0, 1)]
            propagated = [[[sum(Q(w, denom) for x, w in weights.items() if label in tags[side][x])
                            for label in colors] for weights in walks] for side in (0, 1)]
            for a, b in product(range(4), repeat=2):
                left, right = propagated[0][a], propagated[1][b]
                dot = sum(x*y for x,y in zip(left, right))
                direct = sum(Q(wx*wy, denom**2) * len(set(tags[0][x]) & set(tags[1][y]))
                             for x,wx in walks[a].items() for y,wy in walks[b].items())
                assert direct == dot
                # Coordinate-wise Cauchy-Schwarz, before summing the two endpoint errors.
                for diff, partner in (([x-y for x,y in zip(left, means[0])], right),
                                      ([x-y for x,y in zip(right, means[1])], means[0])):
                    assert sum(x*y for x,y in zip(diff, partner))**2 <= size * sum(x*x for x in diff)
                walk_cases += 1

    # Two original pivots have different trim fractions and the opposite-sign lists differ.
    def seed_list(w, i):
        return ((0, w//2, i % 2), (1, ((w+1) % 8)//2, (i+w) % 2))

    injected = tuple(permutations(range(3)))
    retained = marked = all_marked = Q(0)
    trim = Q(7, 8)
    indexed = 0
    for n in (8, 6):
        lists = [tuple(range(n)), tuple((j+3) % 8 for j in range(n)), tuple(range(n))]
        weight = Q(n, 16) / (trim * n**3 * len(injected))
        for word in product(*lists):
            for i,j,_ in injected:
                overlap = len(set(seed_list(word[0], i)) & set(seed_list(word[1], j)))
                all_marked += weight * overlap
                if len(set(word)) == 3:
                    retained += weight
                    marked += weight * overlap
                indexed += 1
    direct_bound = Q(2*2, 8) / trim
    assert 0 < marked < all_marked <= direct_bound and marked/retained <= direct_bound/retained
    eta = Q(1, 2**25)
    tau = eta / 2**62
    bounds = []
    for endpoints, d, parents in ((2, 10, 1000), (2, 100, 100),
                                  (1, 1, 54954), (1, 1, 54955)):
        dirty = (endpoints**2*d*parents*eta/(1-eta)
                 + (58*endpoints*d+19)*eta + 5220*endpoints**2*d*d*tau)
        price = (1-dirty)*fair_star_price(0)
        if endpoints == 2:
            assert price - Q(3,32) > Q(9, 10**6)
        else:
            assert (price > Q(3, 32)) == (parents == 54954)
        bounds.append((endpoints, d, parents, float(dirty), float(price)))
    return hash_cases, walk_cases, indexed, bounds


if __name__ == "__main__":
    print("four-site words, fair and one-pair prices, needed coverage", exact_local(), flush=True)
    print("edge correspondences, three-connected controls, local affine marginals",
          affine_character_controls(), flush=True)
    print("literal translated cycle words and nonempty full marginal fibers", translated_cycles(), flush=True)
    print("hash atoms, 50000-component collision bound and price", hash_controls(), flush=True)
    print("overlapping hash atoms, vector walk products, injected triples, bulk prices",
          seed_controls(), flush=True)
    print("named tile, quartets, contradictions, coverage, mean, output, fresh draws, physical",
          named_controls(), flush=True)
    large, checks = torus_tiles(4)
    law = NamedPairLaw(large)
    assert min(law.coverage.values()) >= 1 and nx.is_connected(law.model.interaction)
    loss, word = law.word()
    assert literal_score(large, word) == loss <= law.starting_loss()
    print("side-four torus, disjoint odd obstructions, certified mean, named score",
          len(large), checks, float(law.starting_loss()), loss)
