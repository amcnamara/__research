"""Verify the seven-edge obstruction and extract actual chains from a named selector."""

from collections import Counter
from itertools import combinations, permutations, product

from check_cross_edges_in_two_side_six_matching_obstructions import (
    maximum_size, positions, two_column_price, valid,
)
from check_optimal_shared_inversions_for_matching_by_forest_parity import mask
from check_shared_negations_on_matching_products import pack
from shared_inversions_for_maximum_cardinality_matching import change_levels, weight_maximum


# One pendant edge followed by both complete rows in row-major order.
SEED_EDGES = ((0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2))
SMALL_MASKS = (18, 19, 22, 23, 63, 82, 83, 123, 127)
# Index into the increasing list of maximum masks, for each of the 128 inputs.
FIVE_CHANGE_CHOICE = (
    '0000001000001121001000000000111100000000000000000000010000100000'
    '0000000000000000000000000102103000010000001000000002003000000030'
)


def subsets(edges):
    """Expand a compact cube in the order of the given original edge positions."""
    graphs = [0]
    for e in edges:
        graphs += [g | (1 << e) for g in graphs]
    return graphs


def seed_menus():
    expanded = subsets(3*r+c for r, c in SEED_EDGES)
    legal = [w for w, graph in enumerate(expanded) if valid(graph, graph, 3, 3)]
    menus = []
    for g in range(128):
        rank = maximum_size(expanded[g], 3, 3)
        menus.append([w for w in legal if not w & ~g and w.bit_count() == rank])
    return menus


def four_change_obstruction(menus):
    """Check all legal choices on the nine masks using necessary comparable-pair conditions."""
    # Swapping the two full rows exchanges the two top choices.
    assert menus[127] == [41, 69]
    domains = {}
    for g in SMALL_MASKS:
        words = [69] if g == 127 else menus[g]
        rank = words[0].bit_count()
        domains[g] = {(w, d) for w in words
                      for d in range(g.bit_count()-rank, min(4, g.bit_count()-1)+1)}
    checks = [(g, h) for g in SMALL_MASKS for h in SMALL_MASKS if g != h and not g & ~h]
    initial = sum(map(len, domains.values()))
    while all(domains.values()):
        count = sum(map(len, domains.values()))
        for g, h in checks:
            pairs = [(a, b) for a in domains[g] for b in domains[h]
                     if a[1] + bool(a[0] & ~b[0]) <= b[1]]
            domains[g].intersection_update(a for a, _ in pairs)
            domains[h].intersection_update(b for _, b in pairs)
        if count == sum(map(len, domains.values())):
            raise AssertionError("the nine-mask contradiction did not close")
    return len(checks), initial


def both_top_words(menus):
    """Use the supervisor's fifteen-mask union, without choosing a top matching."""
    graphs = (18, 19, 22, 23, 26, 27, 50, 51, 63, 82, 83, 95, 119, 123, 127)
    totals = Counter()
    for words in product(*(menus[g] for g in graphs)):
        seeded = []
        inside = []
        for j, g in enumerate(graphs):
            lower = g.bit_count() - words[j].bit_count()
            local = 0
            for i, h in enumerate(graphs[:j]):
                if not h & ~g:
                    charge = bool(words[i] & ~words[j])
                    lower = max(lower, seeded[i] + charge)
                    local = max(local, inside[i] + charge)
            seeded.append(lower)
            inside.append(local)
        totals[words[-1], seeded[-1], inside[-1]] += 1
    assert totals == {(41, 5, 3): 16, (69, 5, 3): 16, (41, 5, 4): 80, (69, 5, 4): 80}
    return sorted(totals.items())


def protected_rows_audit():
    """On all labelled six-row placements, charge every admissible reported deletion."""
    n = 6
    triples = [sum(1 << (3*r+c) for c, r in enumerate(rows))
               for rows in permutations(range(n), 3)]
    parents = reports = deletions = terminals = 0
    for rows in combinations(range(n), 2):
        protected = sum(7 << (3*r) for r in rows)
        exterior = ((1 << (3*n))-1) ^ protected
        for rest in subsets(positions(exterior))[1:]:
            graph = protected | rest
            if rest & (rest-1) == 0:
                # Name the pendant row first and make its unique column column zero.
                r, c = divmod(rest.bit_length()-1, 3)
                row_map = (r,) + rows
                col_map = (c,) + tuple(j for j in range(3) if j != c)
                lifted = sum(1 << (3*row_map[i]+col_map[j]) for i, j in SEED_EDGES)
                assert graph == lifted
                terminals += 1
                continue
            parents += 1
            for word in triples:
                if word & ~graph:
                    continue
                reports += 1
                active = word & rest
                assert active
                for e in positions(active):
                    left = rest ^ (1 << e)
                    # Exhibit a maximum in the child using one surviving exterior edge.
                    survivor = left & -left
                    _, c = divmod(survivor.bit_length()-1, 3)
                    other = [j for j in range(3) if j != c]
                    child_word = survivor | (1 << (3*rows[0]+other[0])) | (1 << (3*rows[1]+other[1]))
                    assert not child_word & ~(graph ^ (1 << e)) and child_word & ~word
                    deletions += 1
    return parents, reports, deletions, terminals


class CircuitWords:
    def __init__(self, n):
        self.n = n
        self.program = weight_maximum(n)
        self.cache = {}

    def load(self, graphs):
        fresh = list(dict.fromkeys(g for g in graphs if g not in self.cache))
        if fresh:
            values = self.program.circuit.evaluate(pack(fresh, self.n**2), (1 << len(fresh))-1)
            for k, g in enumerate(fresh):
                w = mask(values, self.program.incidence, 1 << k)
                assert valid(w, g, self.n, self.n)
                assert w.bit_count() == maximum_size(g, self.n, self.n)
                self.cache[g] = w

    def word(self, g):
        self.load([g])
        return self.cache[g]


def three_column_chain(reader, columns, fixed):
    n = reader.n
    varying = sum(1 << (r*n+c) for r in range(n) for c in columns)
    protected = sum(1 << (r*n+c) for r in (0, 1) for c in columns)
    graph = varying
    history = [fixed | graph]
    while (graph & ~protected).bit_count() > 1:
        reported = reader.word(fixed | graph) & varying
        assert reported.bit_count() == 3
        outside = reported & ~protected
        assert outside
        graph ^= outside & -outside
        history.append(fixed | graph)
    assert len(history)-1 == 3*n-7
    tail = [fixed | g for g in subsets(positions(graph))]
    reader.load(tail)
    words = [reader.word(g) & varying for g in tail]
    levels = change_levels(words)
    assert levels[-1] >= 5
    g = len(tail)-1
    while g:
        for e in positions(g):
            h = g ^ (1 << e)
            if levels[g] == levels[h] + bool(words[h] & ~words[g]):
                history.append(tail[h])
                g = h
                break
        else:
            raise AssertionError("missing predecessor in the seed cube")
    assert all((a ^ b).bit_count() == 1 and not b & ~a for a, b in zip(history, history[1:]))
    changes = sum(bool(reader.word(b) & varying & ~reader.word(a)) for a, b in zip(history, history[1:]))
    assert changes == 3*n-7 + levels[-1]
    return history, changes


def side_six_chain():
    n = 6
    reader = CircuitWords(n)
    first = sum(7 << (n*r) for r in range(n))
    upper, high = three_column_chain(reader, (3, 4, 5), first)
    lower, low = three_column_chain(reader, (0, 1, 2), 0)
    assert upper[-1] == lower[0] == first
    chain = upper + lower[1:]
    assert chain[0] == (1 << 36)-1 and chain[-1] == 0 and len(chain) == 37
    cost = sum(bool(reader.word(b) & ~reader.word(a)) for a, b in zip(chain, chain[1:]))
    circuit = reader.program.circuit
    assert cost >= high+low >= 32 and circuit.ops.count(2) == len(circuit.inversions) == 6
    return len(circuit.ops), len(reader.program.incidence), len(reader.cache), high, low, cost, chain


if __name__ == '__main__':
    menus = seed_menus()
    print('nine-mask comparable pairs and initial labels', four_change_obstruction(menus))
    print('both top words (top, seeded, internal), reports', both_top_words(menus))
    chosen = [menu[int(index)] for menu, index in zip(menus, FIVE_CHANGE_CHOICE, strict=True)]
    assert change_levels(chosen)[-1] == 5
    print('seed input masks and exact decreases', len(chosen), 5)
    print('six-by-two control (inputs, reachable, boundary, decreases)', two_column_price())
    print('protected placements: parents, reports, charged deletions, terminal relabellings',
          protected_rows_audit(), flush=True)
    print('side six: gates, outputs, verified inputs, projected costs, full cost, descending chain',
          side_six_chain())
