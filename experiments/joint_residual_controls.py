"""Recognize signed convex factors from proper clauses and decode their weighted matching."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile


def forbid(sites, bits):
    return tuple((i + 1) * (-1 if v else 1) for i, v in zip(sites, bits))


def printed(edges, flipped, external):
    clauses = []
    by_vertex = defaultdict(list)
    next_site = 2 * len(edges)
    for e, (v, w) in enumerate(edges):
        left, right = 2 * e, 2 * e + 1
        by_vertex[v].append((left, (e, v) in flipped))
        by_vertex[w].append((right, (e, w) in flipped))
        gauge = (e % 3 == 1)
        by_vertex[w][-1] = (right, ((e, w) in flipped) ^ gauge)
        for a, b, pad in product(range(2), repeat=3):
            if a ^ b != gauge:
                clauses.extend([forbid((left, right, next_site), (a, b, pad))] * 16)
        next_site += 1
        if e in external:
            for u, v in product(range(2), repeat=2):
                clauses.extend([forbid((left, next_site, next_site + 1), (1, u, v))] * 2)
            next_site += 2
    for star in by_vertex.values():
        assert len(star) == 3
        sites = [s for s, _ in star]
        for raw in product(range(2), repeat=3):
            count = sum(v ^ gauge for v, (_, gauge) in zip(raw, star))
            clauses.extend([forbid(sites, raw)] * (1, 0, 1, 3)[count])
    return clauses


def chart_polynomial(clauses):
    tables = defaultdict(Counter)
    for row in clauses:
        scope = tuple(sorted(abs(i) - 1 for i in row))
        pattern = tuple(-(i + 1) in row for i in scope)
        tables[scope][pattern] += 1
    copies = {}
    equalities = []
    for scope, table in tables.items():
        if max(table.values()) < 16:
            continue
        candidates = [(i, j, d) for i, j in combinations(range(3), 2) for d in (0, 1)
                      if all(table[row] == 16 * ((row[i] ^ row[j]) != d)
                             for row in product(range(2), repeat=3))]
        assert len(candidates) == 1
        i, j, d = candidates[0]
        equalities.append((scope[i], scope[j], d))
    for index, (left, right, gauge) in enumerate(sorted(equalities)):
        assert left not in copies and right not in copies
        copies[left], copies[right] = (index, 0), (index, gauge)
    extra = len(equalities)
    for scope in tables:
        for s in scope:
            if s not in copies:
                copies[s] = extra, 0
                extra += 1
    poly = Counter()
    for scope, table in tables.items():
        for bad, weight in table.items():
            mono = {frozenset(): weight}
            for s, b in zip(scope, bad):
                index, gauge = copies[s]
                new = Counter()
                for support, val in mono.items():
                    if b ^ gauge:
                        new[support | {index}] += val
                    else:
                        new[support] += val
                        new[support | {index}] -= val
                mono = new
            poly.update(mono)
    poly = {s: v for s, v in poly.items() if v}
    assert all(all(i < len(equalities) for i in s) for s in poly)
    return poly, copies


def recognize(poly):
    nonlinear = [s for s in poly if len(s) >= 2]
    scopes = [s for s in nonlinear if not any(s < other for other in nonlinear)]
    assert all(len(s & t) <= 1 for s, t in combinations(scopes, 2))
    assert max(Counter(i for s in scopes for i in s).values(), default=0) <= 2
    prices = Counter({next(iter(s)): v for s, v in poly.items() if len(s) == 1})
    constant = poly.get(frozenset(), 0)
    factors = []
    for scope in scopes:
        sites = sorted(scope)
        local = [(sum(1 << sites.index(i) for i in s), poly[s]) for s in nonlinear if s <= scope]
        for mask in range(1 << len(sites)):
            table = [sum(v for s, v in local if (u ^ mask) & s == s)
                     for u in range(1 << len(sites))]
            linear = [table[1 << j] - table[0] for j in range(len(sites))]
            radial = defaultdict(set)
            for u, value in enumerate(table):
                radial[u.bit_count()].add(value - table[0] -
                                          sum(v for j, v in enumerate(linear) if u >> j & 1))
            if any(len(vals) != 1 for vals in radial.values()):
                continue
            phi = [next(iter(radial[j])) for j in range(1 + len(sites))]
            if any(a + c < 2 * b for a, b, c in zip(phi, phi[1:], phi[2:])):
                continue
            gauges = [(mask >> j) & 1 for j in range(len(sites))]
            constant += table[0] + sum(v * g for v, g in zip(linear, gauges))
            prices.update({i: v * (1 - 2 * g) for i, v, g in zip(sites, linear, gauges)})
            factors.append((dict(zip(sites, gauges)), phi))
            break
        else:
            raise ValueError("nonconvex factor")
    return constant, prices, factors


def matching_graph(constant, prices, factors):
    # The native examples have two incidences at every coordinate.
    slots_by_var = defaultdict(list)
    total = 0
    for signs, phi in factors:
        constant += phi[0]
        slots = list(enumerate([b - a for a, b in zip(phi, phi[1:])], total))
        total += len(slots)
        for i, g in signs.items():
            slots_by_var[i].append((slots, g))
    mandatory_start = total
    edges = {}
    decisions = {}
    def add(i, j, cost, dec=None):
        pair = tuple(sorted((i, j)))
        assert pair not in edges
        edges[pair] = cost
        if dec is not None:
            decisions[pair] = dec
    for e, (left, right) in sorted(slots_by_var.items()):
        lslots, a = left
        rslots, b = right
        if a == b:
            add(total, total + 1, prices[e] * a, (e, a))
            for slot, marginal in lslots:
                add(total, slot, marginal + prices[e] * (1 - a), (e, 1 - a))
            for slot, marginal in rslots:
                add(total + 1, slot, marginal)
            total += 2
        else:
            for slots, sign in (left, right):
                for slot, marginal in slots:
                    add(total, slot, marginal + prices[e] * (1 - sign), (e, 1 - sign))
            total += 1
    return constant, mandatory_start, total, edges, decisions


def finite_matching(graph):
    _, start, total, edges, _ = graph
    adjacency = defaultdict(list)
    for i, j in edges:
        adjacency[i].append(j)
        adjacency[j].append(i)
    @lru_cache(None)
    def best(used):
        i = next((i for i in range(start, total) if not (used >> i & 1)), None)
        if i is None:
            return 0, ()
        candidates = []
        for j in adjacency[i]:
            if used >> j & 1:
                continue
            pair = tuple(sorted((i, j)))
            cost, suffix = best(used | (1 << i) | (1 << j))
            candidates.append((cost + edges[pair], (pair,) + suffix))
        return min(candidates, default=(float("inf"), ()))
    return best(0)[1]


def unpack(graph, selected):
    constant, first, total, edges, choices = graph
    endpoints = [i for edge in selected for i in edge]
    assert len(set(endpoints)) == len(endpoints) and set(range(first, total)) <= set(endpoints)
    dec = [choices[edge] for edge in selected if edge in choices]
    assert len({i for i, _ in dec}) == len(dec)
    return constant + sum(edges[e] for e in selected), sum(v << i for i, v in dec)


def direct(poly, x):
    return sum(v for s, v in poly.items() if all(x >> i & 1 for i in s))


def inspect(edges, flipped, external, solver, expected=None):
    clauses = printed(edges, flipped, external)
    poly, copies = chart_polynomial(clauses)
    factors = recognize(poly)
    graph = matching_graph(*factors)
    cost, word = unpack(graph, solver(graph))
    assert cost == direct(poly, word)
    physical = sum((((word >> i) & 1) ^ g) << site for site, (i, g) in copies.items())
    raw = sum(all((physical >> (abs(lit) - 1) & 1) == (lit < 0) for lit in row)
              for row in clauses)
    assert raw == cost
    if expected is None:
        expected = min(direct(poly, x) for x in range(1 << len(edges)))
    assert cost == expected
    return len(edges), len(clauses), cost


def module_graph():
    # Five four-cycles whose external edges contract to K5.
    edges = [(4 * i + j, 4 * i + (j + 1) % 4) for i in range(5) for j in range(4)]
    external = set()
    for i, j in combinations(range(5), 2):
        external.add(len(edges))
        edges.append((4 * i + [u for u in range(5) if u != i].index(j),
                      4 * j + [u for u in range(5) if u != j].index(i)))
    return edges, external


def boost_controls():
    # Standard weighted blossom for the 30-orientation benchmark, without enumerating 2^30 words.
    source = r'''
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/maximum_weighted_matching.hpp>
#include <iostream>
#include <vector>
int main() {
    using namespace boost;
    using G = adjacency_list<vecS, vecS, undirectedS, no_property, property<edge_weight_t, long long>>;
    int n, m;
    std::cin >> n >> m;
    G g(n);
    for (int j = 0; j < m; ++j) {
        int x, y; long long w;
        std::cin >> x >> y >> w;
        add_edge(x, y, w, g);
    }
    std::vector<G::vertex_descriptor> mate(n);
    maximum_weighted_matching(g, make_iterator_property_map(mate.begin(), get(vertex_index, g)));
    for (int i = 0; i < n; ++i)
        if (mate[i] != graph_traits<G>::null_vertex() && i < static_cast<int>(mate[i]))
            std::cout << i << " " << mate[i] << "\n";
}'''
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / "weighted.cpp", Path(tmp) / "weighted"
        src.write_text(source)
        subprocess.run(["c++", "-O2", "-std=c++17", "-I/opt/homebrew/include", str(src), "-o", str(exe)],
                       check=True, capture_output=True)
        def solve(graph):
            _, first, n, edges, _ = graph
            bonus = 2 * sum(abs(v) for v in edges.values()) + 1
            lines = [f"{n} {len(edges)}"]
            for (i, j), v in edges.items():
                weight = bonus * ((i >= first) + (j >= first)) - v
                lines.append(f"{i} {j} {weight}")
            run = subprocess.run([str(exe)], input="\n".join(lines), text=True, capture_output=True,
                                 check=True, timeout=20)
            return [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
        edges, external = module_graph()
        fail = {(4 * i, 4 * i) for i in range(5)}
        return [inspect(edges, flips, external, solve, target) for flips, target in [(set(), 0), (fail, 5)]]


def parity_envelope():
    m = 7
    values = []
    for word in range(1 << m):
        def cost(y):
            wrong = sum(((y >> i) ^ (y >> (i + 1)) ^ (word >> i)) & 1 for i in range(m))
            return wrong + (y & 1) + (y >> m)
        values.append(min(cost(y) for y in range(1 << (m + 1))))
    assert values == [x.bit_count() % 2 for x in range(1 << m)]
    assert sum((-1) ** (m - x.bit_count()) * v for x, v in enumerate(values)) != 0


def binary_insert(v, pivots):
    while v and v.bit_length() in pivots:
        v ^= pivots[v.bit_length()]
    if v:
        pivots[v.bit_length()] = v


def constrained_face_control():
    # Five compulsory vertices, three optional slots, their clones and one parity dummy.
    weighted = {(0, 1): (0, 0), (2, 3): (0, 0), (0, 2): (0, 1),
                (1, 3): (0, 0), (0, 3): (0, 2), (1, 2): (0, 0),
                (4, 5): (0, 0), (4, 6): (1, 4), (6, 7): (0, 0)}
    for slot in range(5, 8):
        weighted[slot, slot + 3] = 0, 0
    weighted.update({e: (0, 0) for e in combinations(range(8, 12), 2)})
    vertices = tuple(range(12))
    @lru_cache(None)
    def actual(active):
        if not active:
            return [(0, 0)]
        i = active[0]
        out = []
        for j in active[1:]:
            if (i, j) in weighted:
                cost, label = weighted[i, j]
                rest = tuple(x for x in active if x not in (i, j))
                out.extend((cost + a, label ^ b) for a, b in actual(rest))
        return out
    pairs = actual(vertices)
    optimal = {syndrome for cost, syndrome in pairs if cost == 0}
    assert optimal == {0, 1, 2} and (1, 4) in pairs and len(pairs) > len(set(pairs))
    basis = {}
    base = min(optimal)
    while True:
        normal = {}
        for u in range(8):
            if all((u & v).bit_count() % 2 == 0 for v in basis.values()):
                binary_insert(u, normal)
        witness = next((s for u in normal.values() for s in optimal
                        if ((s ^ base) & u).bit_count() % 2), None)
        if witness is None:
            break
        binary_insert(witness ^ base, basis)
    assert len(basis) == 2 and 3 not in optimal
    from random import Random
    rng = Random(2026)
    prime = 104729
    indeterminates = {edge: rng.randrange(1, prime) for edge in weighted}
    def pfaffian(u, z):
        @lru_cache(None)
        def recurse(active):
            if not active:
                return 1
            i = active[0]
            total = 0
            for position, j in enumerate(active[1:]):
                if (i, j) not in weighted:
                    continue
                cost, label = weighted[i, j]
                rest = tuple(x for x in active if x not in (i, j))
                sign = (-1) ** ((position + (u & label).bit_count()) % 2)
                total += sign * indeterminates[i, j] * z ** cost * recurse(rest)
            return total % prime
        return recurse(vertices)
    for rank in (2, 3):
        sizes = 1 << rank
        values = [(pfaffian(u, 0), pfaffian(u, 1)) for u in range(sizes)]
        for target in range(sizes):
            coeff = [sum((-1) ** ((u & target).bit_count() % 2) * xs[j]
                         for u, xs in enumerate(values)) % prime for j in range(2)]
            for level, value in [(0, coeff[0]), (1, (coeff[1] - coeff[0]) % prime)]:
                assert bool(value) == any(c == level and (s & (sizes-1)) == target for c, s in pairs)
    return len(pairs), len(basis), sorted(optimal)


def all_pair_partitions(remaining):
    if not remaining:
        yield ()
        return
    first = remaining[0]
    for rest in all_pair_partitions(remaining[1:]):
        yield ((first,),) + rest
    for j, second in enumerate(remaining[1:], 1):
        unused = remaining[1:j] + remaining[j+1:]
        for rest in all_pair_partitions(unused):
            yield ((first, second),) + rest


def equality_face_control():
    # Four copies of each of three clauses; the all-ones witness has one true literal per clause.
    n, m = 3, 12
    minimum_groups, minimum_free, tested, attaining = m, m, 0, None
    for blocks in all_pair_partitions(tuple(range(m))):
        tested += 1
        free = sum(all(j >= 4 for j in block) for block in blocks)
        minimum_groups = min(minimum_groups, len(blocks))
        minimum_free = min(minimum_free, free)
        if free == 2 and len(blocks) == 6:
            attaining = blocks
    assert tested == 140152 and (minimum_groups, minimum_free) == (6, 2)
    # Independent choices at three variables: ranks add because equality checks do not cross variables.
    minimum_cube_rank = n * minimum_free  # Each variable has a frozen group.
    minimum_face_rank = n * (minimum_groups - 1)
    assert minimum_cube_rank == 6 and minimum_face_rank == 15
    # Even at all-zero, each clause has two true literals on different old variables.
    # Hence changing ANY one group alone still satisfies. Its syndrome column is realized.
    lookup = {}
    for i in range(n):
        for g, block in enumerate(attaining):
            for j in block:
                lookup[i, (j + 4*i) % m] = 6*i + g
    clauses = []
    frozen = set()
    for j in range(m):
        good = j // 4
        frozen.add(lookup[good, j])
        mask = sum(1 << lookup[i, j] for i in range(n))
        bad = mask ^ (1 << lookup[good, j])
        clauses.append((mask, bad))
    def passing(word):
        return all(word & mask != bad for mask, bad in clauses)
    def syndrome(word):
        result = 0
        for i in range(n):
            chunk = (word >> (6*i)) & 63
            result |= ((chunk >> 1) ^ (31 if chunk & 1 else 0)) << (5*i)
        return result
    assert all(passing(1 << i) for i in range(18))
    free = sorted(set(range(18)) - frozen)
    values = []
    for bits in range(1 << len(free)):
        word = (1 << 18) - 1
        word ^= sum((bits >> j & 1) << i for j, i in enumerate(free))
        assert passing(word)
        values.append(syndrome(word))
    assert len(set(values)) == 1 << minimum_cube_rank and values[0] == 0
    for pin in range(1, 1 << len(free)):
        assert len({v for j, v in enumerate(values) if not (j & pin).bit_count() % 2}) == 32
    basis = {}
    number = 0
    for word in range(1 << 18):
        if passing(word):
            number += 1
            if len(basis) < 15:
                binary_insert(syndrome(word), basis)
    assert len(basis) == minimum_face_rank
    return tested, minimum_cube_rank, minimum_face_rank, len(values), number


if __name__ == "__main__":
    parity_envelope()
    edges = list(combinations(range(4), 2))
    for mask in range(32):
        flips = {(e, edges[e][0]) for e in range(5) if mask >> e & 1}
        inspect(edges, flips, {2, 4}, finite_matching)
    print("Compared 32 signed cubic costs against all 64 orientations and explicit physical clauses.")
    if "--boost" in sys.argv:
        print("Orientations, printed clauses, recovered raw optimum:", boost_controls())
    print("Perfect matchings, discovered optimal rank, realized syndromes:", constrained_face_control())
    print("Pair partitions per variable, minimum cube/face rank, cube size, zero-cost words:",
          equality_face_control())

def optional_parity_completion_control():
    """Count internal perfect matchings for every pattern of occupied leaf ports."""
    from functools import cache
    from itertools import permutations

    slot_counts = [
        sum(0 in targets for targets in permutations(range(3), active))
        for active in range(1, 4)
    ]
    assert slot_counts == [1, 4, 6]
    patterns = 0
    for leaves in range(2, 9):
        adjacency = []
        boundary = []

        def connect(left, right):
            adjacency[left] |= 1 << right
            adjacency[right] |= 1 << left

        def build(size):
            start = len(adjacency)
            adjacency.extend([0, 0, 0])
            connect(start, start+1)
            connect(start+1, start+2)
            connect(start+2, start)
            for side, count in enumerate((size//2, size-size//2)):
                if count == 1:
                    boundary.append(start+side)
                else:
                    connect(start+side, build(count))
            return start+2

        root = build(leaves)

        @cache
        def matching_count(mask):
            if not mask:
                return 1
            first = mask & -mask
            rest = mask ^ first
            options = adjacency[first.bit_length()-1] & rest
            answer = 0
            while options:
                bit = options & -options
                answer += matching_count(rest ^ bit)
                options ^= bit
            return answer

        full = (1 << len(adjacency))-1
        for leaf_mask in range(1 << leaves):
            removed = sum(1 << port for i,port in enumerate(boundary) if leaf_mask >> i & 1)
            for root_bit in (0,1):
                mask = (full ^ removed) ^ (root_bit << root)
                expected = (leaf_mask.bit_count()+root_bit+leaves-1) % 2 == 0
                assert matching_count(mask) == int(expected)
                patterns += 1
    print("Optional-slot multiplicities and exact parity-tree boundary counts:", slot_counts, patterns)


if __name__ == "__main__":
    optional_parity_completion_control()
