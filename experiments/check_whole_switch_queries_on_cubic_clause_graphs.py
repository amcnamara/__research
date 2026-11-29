"""Exact bank covers, finite tree messages, cubic expanders and complete signed proposals."""

from collections import Counter, deque
from fractions import Fraction as F
from random import Random

import networkx as nx

from check_native_sampling_after_summing_private_leaves import full_atom
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from heralded_parity_queries import walsh
from whole_switch_queries_on_cubic_clause_graphs import (
    CubicRowCover, RowStateVector, reference_sampler, set_bits,
)
from witness_pencils import gf_mul


def clauses_for(graph, seed=77294):
    rng = Random(seed)
    nodes = sorted(graph.nodes())
    edges = sorted(graph.edges())
    names = rng.sample(range(1, len(nodes)+len(edges)+1), len(nodes)+len(edges))
    ids = dict(zip(nodes, names))
    clauses = []
    for j, (u, v) in enumerate(edges):
        sites = [ids[u], ids[v], names[len(nodes)+j]]
        rng.shuffle(sites)
        clauses.append(tuple(s if rng.getrandbits(1) else -s for s in sites))
    rng.shuffle(clauses)
    return clauses


def cover_by_all_banks(g):
    """Independent downward subset minima over the unions of every printed row bank."""
    width = len(g.names)
    costs = bytearray([g.m+1])*(1 << width)
    unions = [0]*(1 << g.m)
    costs[0] = 0
    for bank in range(1, len(unions)):
        bit = bank & -bank
        e = bit.bit_length()-1
        union = unions[bank^bit] | sum(1 << j for j in g.scopes[e])
        costs[union] = min(costs[union], bank.bit_count())
        unions[bank] = union
    for j in range(width):
        half = 1 << j
        for start in range(0, len(costs), 2*half):
            for i in range(start, start+half):
                if costs[i+half] < costs[i]:
                    costs[i] = costs[i+half]
    return costs


def finite_banks():
    counts = Counter()
    tables = []
    graphs = (nx.complete_graph(4), nx.complete_bipartite_graph(3, 3),
              nx.circular_ladder_graph(3), nx.cubical_graph())
    rng = Random(25773)
    for graph in graphs:
        g = CubicRowCover(clauses_for(graph))
        costs = cover_by_all_banks(g)
        extra = [len(g.extra_rows(marked)) for marked in range(1 << g.n)]
        hist = Counter()
        for mask, reference in enumerate(costs):
            forced, marked = g.residual(mask)
            assert forced.bit_count()+extra[marked] == reference
            hist[reference] += 1
        mean = F(sum(c*v for c, v in hist.items()), len(costs)*g.m)
        assert F(205, 384) <= mean <= F(1649, 3072)
        triangles = sum(nx.triangles(graph).values())//3
        if not triangles:
            assert mean <= F(823, 1536)
        if g.n == 4:
            assert list(sorted(hist.items())) == list(enumerate((1, 34, 221, 384, 272, 96, 16)))
        trials = range(len(costs)) if g.n == 4 else [rng.randrange(len(costs)) for _ in range(200)]
        for mask in trials:
            path = g.schedule(mask)
            restored = 0
            for e, char in path:
                restored ^= sum(1 << g.scopes[e][pos] for pos in set_bits(char))
            assert restored == mask and len(path) == len({e for e, _ in path}) == costs[mask]
            counts['optimal assigned row schedules'] += 1
        counts['independent mask minima'] += len(costs)
        tables.append((g.n, g.m, str(mean), tuple(hist[j] for j in range(g.m+1))))
    return tables, dict(counts)


def forest_value(tree):
    """Compute both sides of the tree matching identity on all directed orientations."""
    messages = {}

    def available(u, parent):
        if (u, parent) not in messages:
            messages[u, parent] = not any(available(v, u) for v in tree[u] if v != parent)
        return messages[u, parent]

    return (sum(any(available(v, u) for v in tree[u]) for u in tree)
            -sum(available(u, v) and available(v, u) for u, v in tree.edges()))


def tree_tests():
    tested = 0
    for n in range(2, 14):
        for tree in nx.nonisomorphic_trees(n):
            if max(dict(tree.degree).values()) > 3:
                continue
            exact = len(nx.max_weight_matching(tree, maxcardinality=True))
            assert forest_value(tree) == exact
            tested += 1
    # Outward fixed-point interval, with the displayed independent thousand-billionth enclosure.
    lo, hi = F(0), F(1, 8)
    scale = 1 << 76
    for _ in range(40):
        lower, upper = (1-hi)**2/8, (1-lo)**2/8
        lo, hi = F(int(scale*lower), scale), F(-((-scale*upper)//1), scale)
    cap_lo, cap_hi = F(1, 3)+2*lo, F(1, 3)+2*hi
    assert int(cap_lo*10**15) == int(cap_hi*10**15) == 535374362200620
    # Center, children, incident child edges and the two outgoing boundary edges of each child.
    local = 0
    for degree in (2, 3):
        heard = Counter()
        for marks in range(1 << (degree+1)):
            for edges in range(1 << (3*degree)):
                local += 1
                present = marks & 1 and (edges & ((1 << degree)-1)) == 0
                if present:
                    children = sum(bool(marks & (2 << j)) and
                                   (edges >> (degree+2*j)) & 3 == 0 for j in range(degree))
                    heard[bool(children)] += 1
        norm = 1 << (4*degree+1)
        assert F(heard[False], norm) == F(1, 2**(degree+1))*F(7, 8)**degree
        assert F(heard[True], norm) == F(1, 2**(degree+1))*(1-F(7, 8)**degree)
    return tested, local, str(cap_lo), str(cap_hi)


def morgenstern(modulus):
    """q=2 matrices from Morgenstern's Theorem 5.13 over the indicated even-degree field."""
    q = 1 << (modulus.bit_length()-1)
    p = [[gf_mul(a, b, modulus) for b in range(q)] for a in range(q)]
    i = next(a for a in range(q) if p[a][a]^a == 1)
    inverse = [0]+[row.index(1) for row in p[1:]]
    generators = [(g ^ (i if d else 0), p[2][g ^ (i if d else 0) ^ d])
                  for g, d in ((0, 1), (1, 0), (1, 1))]
    identity = (1, 0, 0, 1)
    ids, queue, graph = {identity: 0}, deque([identity]), nx.Graph()
    while queue:
        mat = queue.popleft()
        a, b, c, d = mat
        for x, y in generators:
            raw = (a ^ p[b][y], p[a][x] ^ b, c ^ p[d][y], p[c][x] ^ d)
            scale = inverse[next(z for z in raw if z)]
            nbr = tuple(p[scale][z] for z in raw)
            if nbr not in ids:
                ids[nbr] = len(ids)
                queue.append(nbr)
            graph.add_edge(ids[mat], ids[nbr])
    assert len(graph) == q**3-q and all(d == 3 for _, d in graph.degree())
    return graph


def root_girth(graph):
    # The Cayley graphs are vertex transitive, so a shortest cycle passes through zero.
    parent = dict(nx.bfs_predecessors(graph, 0))
    distance = nx.single_source_shortest_path_length(graph, 0)
    return min(distance[u]+distance[v]+1 for u, v in graph.edges()
               if parent.get(u) != v and parent.get(v) != u)


class FirstRank(Random):
    def __init__(self, size, rank):
        super().__init__(9401)
        self.size, self.first = size, rank

    def randrange(self, *args):
        if self.first is not None:
            first, self.first = self.first, None
            assert args == (self.size,)
            return first
        return super().randrange(*args)


def native_checks():
    g = CubicRowCover(clauses_for(nx.complete_graph(4)))
    costs = cover_by_all_banks(g)
    N = len(costs)
    rng = Random(112977)
    counts = Counter()
    paths = [g.schedule(mask) for mask in range(N)]
    for switch in range(N):
        changed = [sum((lit < 0) << j for j, lit in enumerate(row)) ^ ref
                   for row, ref in zip(g.switched_rows(switch), g.reference)]
        for mask, path in enumerate(paths):
            parity = sum((changed[e] & char).bit_count() for e, char in path) % 2
            assert parity == (switch & mask).bit_count() % 2
            counts['actual row-sign characters'] += 1
    for decorated in (False, True):
        law = reference_sampler(g, decorated)
        assert law.degree == 3 and 49*law.g[0]*law.g[2] > 25*law.g[1]**2
        _, _, reference_blocks = print_native(g.clauses, decorated)
        masks = literal_masks([row for block in reference_blocks for row in block])
        widths = [sum(1 << (g.names[j]-1) for j in set_bits(shift)) for shift in range(N)]
        for rank in (639, 640):
            backend = RowStateVector(g.switched_rows(467))
            out = g.sample(law, backend, 3, FirstRank(N, rank), one_trial=True)
            assert backend.calls == (3 if rank < 640 else 0)
            full_atom(law, g.translate(out, backend.measured))
            counts['one-trial herald branches'] += 1
        for switch in (0, 11, 467, N-1):
            actual_rows = g.switched_rows(switch)
            for cap in (0, 2, 3, 4, 6):
                backend = RowStateVector(actual_rows)
                out = g.sample(law, backend, cap, rng)
                assert backend.calls == cap
                allowed = [int(c <= cap) for c in costs]
                amplitudes = walsh(allowed)
                assert backend.amplitudes == [amplitudes[x^switch] for x in range(N)]
                A = F(sum(allowed), N)
                assert F(backend.amplitudes[switch]**2, sum(a*a for a in amplitudes)) == A
                counts['printed measurement amplitudes'] += N
                # Every private name is retained. Direct literal checks in the guessed sign frame.
                ref = g.translate(out, backend.measured)
                full_atom(law, ref)
                guessed_law = reference_sampler(CubicRowCover(g.switched_rows(backend.measured)), decorated)
                full_atom(guessed_law, out)
                encoded = sum(z << (name-1) for name, z in out.items())
                true_loss = loss(masks, encoded ^ widths[switch])
                differences = Counter()
                for estimate, shift in enumerate(widths):
                    delta = loss(masks, encoded ^ shift) - true_loss
                    differences[delta] += amplitudes[estimate^switch]**2
                ratio = sum(w*law.t**d for d, w in differences.items())/(sum(allowed)*N)
                assert ratio >= A
                counts['scored full proposal atoms'] += 1
                counts['literal full-mixture row scores'] += len(masks)*N
                counts['named output bits'] += len(out)
    return dict(counts)


def large_graphs():
    rng = Random(341782)
    tables = []
    for modulus in (0b111, 0b10011):
        graph = morgenstern(modulus)
        g = CubicRowCover(clauses_for(graph))
        histogram = Counter()
        for _ in range(128):
            mask = rng.getrandbits(len(g.names))
            forced, marked = g.residual(mask)
            path = g.schedule(mask)
            assert len(path) == forced.bit_count()+len(g.extra_rows(marked))
            recovered = 0
            for e, bits in path:
                recovered ^= sum(1 << g.scopes[e][pos] for pos in set_bits(bits))
            assert recovered == mask
            histogram[len(path)] += 1
        average = F(sum(k*v for k, v in histogram.items()), 128*g.m)
        tables.append((len(graph), g.m, root_girth(graph), str(average)))
        if len(graph) == 60:
            switch = rng.getrandbits(len(g.names))
            for decorated in (False, True):
                law = reference_sampler(g, decorated)
                ref = law.sample(rng)
                word = g.translate(ref, switch)
                _, _, before = print_native(g.clauses, decorated)
                _, _, after = print_native(g.switched_rows(switch), decorated)
                x = sum(v << (name-1) for name, v in ref.items())
                y = sum(v << (name-1) for name, v in word.items())
                assert [loss(literal_masks(block), x) for block in before] == [
                    loss(literal_masks(block), y) for block in after]
    return tables


if __name__ == "__main__":
    for check in (finite_banks, tree_tests, native_checks, large_graphs):
        print(check.__name__, check(), flush=True)
