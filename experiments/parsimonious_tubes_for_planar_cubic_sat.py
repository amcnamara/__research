"""Sparse-square planar cubic replacements preserving each Boolean witness and its loss."""

from collections import Counter
from itertools import combinations

from check_tree_contractions_of_planar_exact_cover_packets import six_panel, tube


def square_count(rows):
    """Count all four-cycles in a simple bipartite incidence, in linear time."""
    shared = Counter(pair for row in rows for pair in combinations(sorted(map(abs, row)), 2))
    return sum(k*(k-1)//2 for k in shared.values())


def loss(rows, word):
    return sum(sum(word[abs(lit)-1] ^ (lit < 0) for lit in row) != 1 for row in rows)


def open_at(rows, row_index, port, external, shift=0):
    """Put an external positive bit at one white port and translate the other names."""
    return tuple(tuple(external if (j, i) == (row_index, port) else shift+v
                       for i, v in enumerate(row)) for j, row in enumerate(rows))


def force_zero_fixture():
    # The first three clauses force variables 1,2,3 to zero and 4 to one.
    seed = [(2, 3, 4), (1, 3, 4), (1, 2, 4),
            (1, 9, 8), (5, 2, 9), (6, 5, 3), (7, 6, 5), (8, 7, 6), (9, 8, 7)]
    # Replace the varying column 5 by the three zero ports of a second copy.
    ports = iter((5, 10, 11))
    rows = [tuple(next(ports) if v == 5 else v for v in row) for row in seed]
    rows.extend(((5, 10, 12), (10, 11, 12), (11, 5, 12)))
    only = (0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1)
    assert loss(rows, only) == 0
    return tuple(rows), only


def tube_phases(length):
    """All three full positive tube phases, from the supplied cyclic incidence."""
    if length < 1:
        raise ValueError("a tube needs at least one ring")
    graph, black, _ = tube(length)
    labels = {v: i for i, v in enumerate(sorted(black, key=repr), 1)}
    white = sorted(graph.nodes-black, key=repr)
    rows = tuple(tuple(labels[b] for b in graph[w]) for w in white)
    bottom = sorted(six_panel(-1)[(-1, 1, 0)])
    words = []
    for residue in range(3):
        chosen = {(-1, 0, i) for i in range(6) if i % 3 == residue}
        incoming, = [i for v, i in zip(bottom, (1, 3, 5)) if v in chosen]
        for j in range(length):
            incoming = (incoming+3) % 6
            chosen.add((j, incoming))
        words.append(tuple(int(v in chosen) for v in labels))
    cap = white.index(("cap",))
    return rows, tuple(words), cap, tuple(labels[(-1, 0, i)] for i in range(6))


class TwoPhaseWire:
    def __init__(self, length):
        base, words, cap, bottom = tube_phases(length)
        # Exclude one cap choice with a closed, uniquely feasible forced-zero component.
        port = next(i for i, v in enumerate(base[cap]) if words[2][v-1])
        old = base[cap][port]
        pin_rows, pin_word = force_zero_fixture()
        attach = next((j, i) for j, row in enumerate(pin_rows) for i, v in enumerate(row) if v == 5)
        n = len(base)
        rows = list(base)
        rows[cap] = tuple(n+5 if i == port else v for i, v in enumerate(rows[cap]))
        rows.extend(open_at(pin_rows, *attach, old, n))
        self.rows = tuple(rows)
        # Open a bottom incidence on which the two surviving words disagree.
        self.output = next(v for v in bottom if words[0][v-1] != words[1][v-1])
        self.edge = next((j, i) for j, row in enumerate(base) for i, v in enumerate(row)
                         if v == self.output)
        self.words = tuple(sorted((word+pin_word for word in words[:2]),
                                  key=lambda z: z[self.output-1]))
        assert all(loss(self.rows, word) == 0 for word in self.words)
        self.length = length


class PaddedSource:
    """Replace each supplied occurrence by its own positive two-pole, keeping the old sign."""

    def __init__(self, old, wire, occurrences=None):
        self.old = tuple(tuple(row) for row in old)
        self.wire = wire
        self.copies = []
        old_rows = [list(row) for row in self.old]
        internal = []
        if occurrences is None:
            occurrences = ((j, i) for j, row in enumerate(self.old) for i in range(len(row)))
        for j, i in sorted(set(occurrences)):
            old_lit = self.old[j][i]
            shift = len(old_rows)+len(internal)
            self.copies.append((j, i, abs(old_lit), shift))
            old_rows[j][i] = (1 if old_lit > 0 else -1)*(shift+wire.output)
            internal.extend(open_at(wire.rows, *wire.edge, abs(old_lit), shift))
        self.rows = tuple(map(tuple, old_rows))+tuple(internal)

    def extend(self, old_word):
        if len(old_word) != len(self.old):
            raise ValueError("expected one bit per original variable")
        result = list(old_word)
        for _, _, v, _ in self.copies:
            result.extend(self.wire.words[old_word[v-1]])
        return tuple(result)

    def project(self, word):
        if len(word) != len(self.rows):
            raise ValueError("expected a complete padded word")
        return tuple(word[:len(self.old)])


class ClauseTubes:
    """Replace a white vertex by hexagonal rings with an exact-one cap."""

    def __init__(self, old, lengths):
        self.old = tuple(tuple(row) for row in old)
        if isinstance(lengths, int):
            lengths = [lengths]*len(self.old)
        self.lengths = tuple(lengths)
        if len(self.lengths) != len(self.old) or any(l < 0 for l in self.lengths):
            raise ValueError("expected one nonnegative ring count per clause")
        self.rows = []
        self.rings = []
        last = len(self.old)
        for old_row, length in zip(self.old, self.lengths):
            incoming = old_row
            layers = []
            for _ in range(length):
                outgoing = (last+1, last+2, last+3)
                last += 3
                for i, lit in enumerate(incoming):
                    self.rows.append((lit, outgoing[(i+1) % 3], outgoing[(i+2) % 3]))
                incoming = outgoing
                layers.append(outgoing)
            self.rows.append(incoming)
            self.rings.append(tuple(layers))
        self.rows = tuple(self.rows)

    def extend(self, word):
        """An attaining extension for every Boolean input, including a failed original row."""
        if len(word) != len(self.old):
            raise ValueError("expected one bit per original variable")
        output = list(word)
        for row, layers in zip(self.old, self.rings):
            incoming = tuple(word[abs(v)-1] ^ (v < 0) for v in row)
            for _ in layers:
                if sum(incoming) == 3:
                    outgoing = (0, 0, 0)
                else:
                    selected = next((i for i, bit in enumerate(incoming) if bit), 0)
                    outgoing = tuple(int(i == selected) for i in range(3))
                output.extend(outgoing)
                incoming = outgoing
        return tuple(output)

    def pull_weights(self, weights, modulus=None):
        """Contract arbitrary product activities onto the original named Boolean variables."""
        if len(weights) != len(self.rows):
            raise ValueError("expected one pair of activities per padded site")
        old = [list(pair) for pair in weights[:len(self.old)]]
        for row, layers in zip(self.old, self.rings):
            for ring in layers:
                for v, site in zip(row, ring):
                    for bit in range(2):
                        entry = old[abs(v)-1][bit] * weights[site-1][bit ^ (v < 0)]
                        old[abs(v)-1][bit] = entry if modulus is None else entry % modulus
        return tuple(map(tuple, old))
