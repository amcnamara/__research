"""Positive-only inclusion lattices and named raw witnesses for the side-four Hall claim."""

from collections import Counter
from itertools import combinations, permutations

import numpy as np

from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from naming_hall_cliques_on_positive_cross_permissions import hall_clique, native_wires


FULL = (1 << 16) - 1


def word_catalogue():
    words = []
    masks = []
    for vertices in combinations(range(8), 5):
        needed = sum(1 << (4 * a + b - 4) for a, b in combinations(vertices, 2) if a < 4 <= b)
        words.append(sum(1 << v for v in vertices))
        masks.append(needed)
    return words, masks


def positive_menus(masks):
    menu = [0] * (FULL + 1)
    for i, needed in enumerate(masks):
        optional = FULL ^ needed
        add = optional
        while True:
            menu[needed | add] |= 1 << i
            if not add:
                break
            add = (add - 1) & optional
    return menu


def child_prices(menu):
    """Lower bounds on an unfolded DAG, including the optimal words at its least level."""
    price = [0] * len(menu)
    top = [0] * len(menu)
    for g, legal in enumerate(menu):
        if not legal:
            continue
        floor, common = 0, legal
        edges = g
        while edges:
            bit = edges & -edges
            edges -= bit
            child = g ^ bit
            if price[child] > floor:
                floor, common = price[child], legal & top[child]
            elif floor and price[child] == floor:
                common &= top[child]
        if not floor:
            price[g], top[g] = 1, legal
        elif common:
            price[g], top[g] = floor, common
        else:
            price[g], top[g] = floor + 1, legal
    return np.array(price), np.array(top, dtype=np.uint64)


class PositiveHost:
    def __init__(self, host, menu, price, best, rebased):
        self.graphs = graphs = np.array([g for g, words in enumerate(menu) if words and not g & ~host])
        assert graphs[-1] == host
        self.menu = np.array([menu[g] for g in graphs], dtype=np.uint64)
        lower = np.array([rebased.get(int(g), 0) for g in graphs])
        self.floor = np.maximum(price[graphs], lower)
        self.best = np.where(price[graphs] >= lower, best[graphs], self.menu)
        index = np.full(FULL + 1, -1, dtype=np.int32)
        index[graphs] = np.arange(len(graphs))
        self.edges = []
        for bit in range(16):
            upper = np.nonzero(graphs & (1 << bit))[0]
            lower = index[graphs[upper] ^ (1 << bit)]
            keep = lower >= 0
            if np.any(keep):
                self.edges.append((lower[keep], upper[keep]))

    def obstruction(self, cap, word):
        levels = np.arange(1, cap + 1)
        domains = np.where(self.floor[:, None] < levels, self.menu[:, None],
                           np.where(self.floor[:, None] == levels, self.best[:, None], np.uint64(0)))
        assert int(self.menu[-1]) >> word & 1 and self.floor[-1] <= cap
        domains[-1, :] = 0
        domains[-1, -1] = np.uint64(1 << word)
        sweep = 0
        while np.all(np.any(domains, axis=1)):
            present = domains != 0
            first = np.argmax(present, axis=1)
            last = cap - 1 - np.argmax(present[:, ::-1], axis=1)
            amended = domains.copy()
            all_words = np.uint64(2 ** 64 - 1)
            for a, b in self.edges:
                high, low = last[b], first[a]
                # At the other endpoint's extreme level an unchanged word is compulsory.
                amended[a] &= np.where(levels - 1 < high[:, None], all_words,
                                      np.where(levels - 1 == high[:, None], domains[b, high][:, None], 0))
                amended[b] &= np.where(levels - 1 > low[:, None], all_words,
                                      np.where(levels - 1 == low[:, None], domains[a, low][:, None], 0))
            if np.array_equal(amended, domains):
                return False, sweep
            domains = amended
            sweep += 1
        return True, sweep


def aligned_missing(g, count):
    zeros = [divmod(i, 4) for i in range(16) if not g >> i & 1]
    return len(zeros) == count and (len({r for r, _ in zeros}) == 1 or len({c for _, c in zeros}) == 1)


def complete_lattices(menu, masks):
    price, best = child_prices(menu)
    rebased = {}
    for graph, bound, missing in [(0x7777, 5, 4), (0xf777, 6, 3), (FULL, 8, 0)]:
        host = PositiveHost(graph, menu, price, best, rebased)
        checks = [host.obstruction(bound, i) for i, needed in enumerate(masks) if not needed & ~graph]
        assert all(dead for dead, _ in checks)
        print('Host, positive inputs, positive cover edges, top pins, largest removal depth',
              hex(graph), len(host.graphs), sum(len(a) for a, _ in host.edges), len(checks),
              max(rounds for _, rounds in checks), flush=True)
        if missing:
            copies = {g for g in range(FULL + 1) if aligned_missing(g, missing)}
            assert len(copies) == (8 if missing == 4 else 32)
            rebased.update(dict.fromkeys(copies, bound + 1))
    copies = [g for g in rebased if aligned_missing(g, 3)]
    categories = Counter()
    for holes in combinations(range(16), 2):
        mask = FULL ^ sum(1 << i for i in holes)
        includes = sum((small & ~mask) == 0 for small in copies)
        categories[aligned_missing(mask, 2), includes] += 1
    assert categories == {(True, 2): 48, (False, 0): 72}
    print('Aligned and unaligned two-edge holes, contained pendants', dict(categories))
    return len(rebased)


def actual_circuit(words, masks, menu):
    program = hall_clique(4)
    circuit = program.circuit
    assert len(circuit.inversions) == circuit.ops.count(2) == 4
    positions = {w: i for i, w in enumerate(words)}
    perms = [sum(1 << (4 * i + j) for i, j in enumerate(p)) for p in permutations(range(4))]
    for start in range(0, FULL + 1, 128):
        graphs = range(start, start + 128)
        inputs = [sum(((g >> e) & 1) << j for j, g in enumerate(graphs)) for e in range(16)]
        values = circuit.evaluate(inputs, (1 << 128) - 1)
        for j, g in enumerate(graphs):
            named = sum((values[rail] >> j & 1) << i for i, (rail, _) in enumerate(program.vertices))
            assert bool(menu[g]) != any(g & p == 0 for p in perms)
            if menu[g]:
                assert named in positions and not masks[positions[named]] & ~g
            else:
                assert named == 0
    print('True circuit gates, shared NOTs, positive and negative outputs', len(circuit.ops),
          len(circuit.inversions), sum(bool(s) for s in menu), menu.count(0), flush=True)
    for isolates, graph in [(1, 0xfffc), (2, 0xffde)]:
        prog = hall_clique(4)
        host_size = 8 + isolates
        host = PermissionHost(host_size, 5)
        physical = native_wires(prog, host)
        signals = prog.circuit.evaluate([(graph >> e) & 1 for e in range(16)], 1)
        bits = bytearray(signals[w] for w in physical)
        selected = {i + 1 for i, (w, _) in enumerate(prog.vertices) if signals[w]}
        assert bits == host.lift(selected) + bytearray(3 * len(host.permissions))
        assert len(prog.circuit.inversions) == 4
        permitted = [int(b < 8 and (a // 4 == b // 4 or graph >> (4 * a + b - 4) & 1))
                     for a, b in combinations(range(host_size), 2)]
        private = list(host.printed_permissions(permitted))
        for block in (host.clauses, private):
            assert all(any(bits[abs(x)] == int(x > 0) for x in triple) for triple in block)
        print('Original padded host, permission mask, selected vertices, bits and zero-loss rows',
              host_size, hex(graph), sorted(selected), len(bits) - 1, len(host.clauses) + len(private), flush=True)


def check():
    words, masks = word_catalogue()
    menu = positive_menus(masks)
    assert len(words) == len(set(masks)) == 56 and len(set(words)) == 56
    assert complete_lattices(menu, masks) == 40
    actual_circuit(words, masks, menu)


if __name__ == '__main__':
    check()
