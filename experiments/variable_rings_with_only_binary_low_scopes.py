"""Print a constant-gap two-scope SAT source using a binary clause at every low node."""

from collections import defaultdict
from dataclasses import dataclass

from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row


@dataclass
class BinaryRingEncoding:
    original: tuple
    rows: tuple
    rings: dict

    @staticmethod
    def links(occurrence):
        # High occurrence ports for incoming, outgoing and clause service, plus the
        # clause high port and two distinct displayed spares of its low clauses.
        return tuple(range(6*occurrence+1, 6*occurrence+7))

    def write_occurrences(self, bits):
        if len(bits) != 3*len(self.original):
            raise ValueError("one bit per old literal occurrence is required")
        out = {}
        for c, clause in enumerate(self.original):
            truths = []
            clause_ports = []
            for j, literal in enumerate(clause):
                i = 3*c+j
                incoming, outgoing, signal, clause_port, ring_dummy, clause_dummy = self.links(i)
                bit = bits[i]
                truths.append(bit ^ (literal < 0))
                clause_ports.append(clause_port)
                out.update({incoming: bit, outgoing: 1-bit, signal: truths[-1],
                            ring_dummy: 0, clause_dummy: 0})
            # Every two-port mask is allowed by the clause high.
            skip = next((j for j in range(3) if truths[j]), 0)
            out.update((v, int(j != skip)) for j,v in enumerate(clause_ports))
        return out

    def extend(self, old):
        return self.write_occurrences([old[abs(v)] for clause in self.original for v in clause])

    def decode(self, word):
        # Repair a nonlegal occurrence high by one bit, then extend its service set
        # to the mode of one occurrence value. Each changed active port reaches one low.
        clones = []
        for c, clause in enumerate(self.original):
            for j, literal in enumerate(clause):
                incoming, outgoing, signal, _, _, _ = self.links(3*c+j)
                demanded = (word[incoming], word[outgoing], word[signal])
                costs = [sum(a > b for a,b in zip(demanded, (v, 1-v, v ^ (literal < 0))))
                         for v in (0, 1)]
                clones.append(int(costs[1] < costs[0]))
        return {v: int(2*sum(clones[i] for i in indices) > len(indices))
                for v,indices in self.rings.items()}


def binary_ring_reprint(old, *, allow_repeated_sites=False, ring_orders=None):
    original = tuple(tuple(row) for row in old)
    if not original or any(len(row) != 3 or 0 in row or
                           (not allow_repeated_sites and len(set(map(abs, row))) != 3) for row in original):
        raise ValueError("expected nonempty proper ternary clauses")
    rings = defaultdict(list)
    for c, clause in enumerate(original):
        for j, lit in enumerate(clause):
            rings[abs(lit)].append(3*c+j)
    if any(len(r) < 2 for r in rings.values()):
        raise ValueError("simple scope incidence requires at least two uses per old variable")
    for v, order in (ring_orders or {}).items():
        order = list(order)
        if v not in rings or sorted(order) != rings[v]:
            raise ValueError("a ring order must permute all occurrences of its variable")
        rings[v] = order
    rows = []
    def put(scope, holes):
        rows.extend(literal_row(scope, h) for h in holes)
    links = BinaryRingEncoding.links
    for c, clause in enumerate(original):
        clause_sites = []
        spares = []
        for j, lit in enumerate(clause):
            i = 3*c+j
            incoming, outgoing, signal, clause_port, ring_dummy, clause_dummy = links(i)
            # Maximal positive service masks are the two polarities of this clone.
            center = outgoing if lit > 0 else incoming
            leaves = [v for v in (incoming, outgoing, signal) if v != center]
            put((*leaves, center), (5, 6, 7))
            put((signal, clause_port, clause_dummy), (0,4))
            clause_sites.append(clause_port)
            spares.append(ring_dummy)
        put(clause_sites, (0,1,7))
        put(spares, (1,2,7))
        next_c = (c+1) % len(original)
        put((links(3*c)[5], links(3*c+1)[5], links(3*next_c+2)[5]), (1,2,7))
    for ring in rings.values():
        for i, following in zip(ring, ring[1:]+ring[:1]):
            _, outgoing, _, _, spare, _ = links(i)
            put((outgoing, links(following)[0], spare), (0,4))
    return BinaryRingEncoding(original, tuple(rows), dict(rings))
