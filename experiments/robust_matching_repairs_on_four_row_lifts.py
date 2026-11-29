"""Round approximate matching syndromes by synchronizing gate occurrences on bounded-degree graphs."""

from collections import Counter
from math import isqrt

from boolean_gates_in_four_lift_matchings import EVEN, MatchingCircuitLift, clean_module_groups
from sampler_local_views import mgg_edges


def colored_links(side):
    """Each simple edge receives one of 15 colors, distinct at either endpoint."""
    used = [set() for _ in range(side*side)]
    for a, b in sorted({tuple(sorted(edge)) for edge in mgg_edges(side)}):
        color = next(i for i in range(15) if i not in used[a] and i not in used[b])
        used[a].add(color)
        used[b].add(color)
        yield a, b, color


def twin_pairs(word, fibers):
    if type(word) is not int or word < 0 or word.bit_length() > 2*fibers:
        raise ValueError("expected a raw word on the printed fiber pairs")
    data = word.to_bytes((fibers+3)//4, "little")
    return [(data[i//4] >> (2*(i % 4))) & 3 for i in range(fibers)]


def raw_table(a, b, c):
    return sum((((a >> (t & 1)) ^ (b >> ((t >> 1) & 1)) ^ (c >> (t >> 2))) & 1) << t
               for t in EVEN)


RAW_TABLES = [raw_table(i & 3, (i >> 2) & 3, i >> 4) for i in range(64)]


def clause_gate_blocks(clauses):
    """Yield the ordered gates for each old clause, using the printer's wire names."""
    fresh = max(abs(v) for clause in clauses for v in clause) + 1
    for clause in clauses:
        gates = []
        false_bits = []
        for literal in clause:
            if literal < 0:
                false_bits.append(-literal)
            else:
                gates.append((literal, literal, fresh, 1))
                false_bits.append(fresh)
                fresh += 1
        gates.append((false_bits[0], false_bits[1], fresh, 0))
        gates.append((fresh, false_bits[2], 0, 0))
        fresh += 1
        yield gates


class RobustMatchingLift(MatchingCircuitLift):
    def __init__(self, clauses, hub_side=17, reference_links=colored_links, *, wire_routings=None):
        if type(hub_side) is not int or hub_side < 7 or hub_side % 2 == 0:
            raise ValueError("the clean synchronization module needs odd side at least seven")
        self.hub_side = hub_side
        self.reference_links = reference_links
        self.wire_routings = {} if wire_routings is None else dict(wire_routings)
        self.clauses = tuple(tuple(c) for c in clauses)
        if (not self.clauses or any(len(c) != 3 or any(type(x) is not int or not x for x in c)
                                   for c in self.clauses)):
            raise ValueError("expected a nonempty list of signed three-literal clauses")
        self.variables = sorted({abs(v) for clause in self.clauses for v in clause})
        gates = []
        self.derived = []
        self.clause_gates = []
        for block in clause_gate_blocks(self.clauses):
            start = len(gates)
            gates.extend(block)
            self.derived.extend(block[:-1])
            self.clause_gates.append((start, len(gates)))
        super().__init__(gates)
        for mod in self.modules[len(self.labels):]:
            self.base.extend(clean_module_groups(mod))

    def _connect_wires(self):
        # An occurrence has exactly one hub attachment, on a passive shore.
        next_cell = 15*len(self.labels)
        self.hubs = {}
        self.hub_for = []
        for wire, path in self.occurrences.items():
            side = isqrt(len(path)-1) + 1
            start = len(self.modules)
            self.hubs[wire] = range(start, start+side*side)
            for m in self.hubs[wire]:
                q = self.hub_side
                self.modules.append([[next_cell + q*s + i for i in range(q)] for s in range(3)])
                next_cell += 3*q
                self.hub_for.append(wire)
            links = self.reference_links if wire == 0 else self.wire_routings.get(wire,colored_links)
            for a, b, color in links(side):
                shore, coord = divmod(color, 6)
                self.modules[start+b][shore][coord] = self.modules[start+a][shore][coord]
            for i, m in enumerate(path):
                passive = ((m % 6)//2 + 1) % 3
                self.modules[m][passive][4] = self.modules[start+i][passive][self.hub_side-1]

    def clause_values(self, inputs):
        values = {v: inputs[v] for v in self.variables}
        if any(v not in (0, 1) for v in values.values()):
            raise ValueError("expected Boolean input values")
        values[0] = 0
        for x, y, z, c in self.derived:
            values[z] = c ^ (values[x] & values[y])
        return values

    def old_loss(self, values):
        return sum(not any(values[abs(v)] ^ (v < 0) for v in c) for c in self.clauses)

    def _raw_from_wires(self, values, common):
        # The first three crossing equations are independent for every valuation.
        exports = self._gate_exports(values, common, 3)
        pairs = [0]*self.fibers
        for m, mod in enumerate(self.modules):
            if m < len(self.labels):
                active = (m % 6)//2
                attachment = (active+1) % 3
                high = [exports[m]]*3
                high[attachment] = 0
                d = common ^ values[self.labels[m]]
            else:
                high = (0, 0, 0)
                d = common ^ values[self.hub_for[m-len(self.labels)]]
            for shore, cells in enumerate(mod):
                pair = high[shore] | ((high[shore] ^ d) << 1)
                for f in cells:
                    pairs[f] = pair
        data = bytearray((self.fibers+3)//4)
        for f, pair in enumerate(pairs):
            data[f//4] |= pair << (2*(f % 4))
        return int.from_bytes(data, "little")

    def raw_witness(self, values, common=0):
        if common not in (0, 1) or not self.values_ok(values):
            raise ValueError("a satisfying wire assignment is required")
        return self._raw_from_wires(values, common)

    def encode(self, inputs, common=0):
        if common not in (0, 1):
            raise ValueError("the common twin difference must be Boolean")
        return self._raw_from_wires(self.clause_values(inputs), common)

    def round_wires(self, word):
        pairs = twin_pairs(word, self.fibers)
        offsets = {}
        for wire, hubs in self.hubs.items():
            votes = []
            for m in hubs:
                differences = {int(pairs[f] in (1, 2)) for side in self.modules[m] for f in side}
                if len(differences) == 1:
                    votes.append(next(iter(differences)))
            offsets[wire] = int(2*sum(votes) > len(votes))
        return {w: value ^ offsets[0] for w, value in offsets.items()}

    def defects(self, word, all_collisions=False):
        """Internal deletions, internal pairs, and optionally all pairs of colliding parity errors."""
        pairs = twin_pairs(word, self.fibers)
        deletions = collisions = 0
        loads = Counter()
        for (a, b, c), rhs in self.base:
            pattern = RAW_TABLES[pairs[a] | (pairs[b] << 2) | (pairs[c] << 4)] ^ rhs
            count = pattern.bit_count()
            deletions += max(0, count-1)
            collisions += count*(count-1)//2
            if all_collisions:
                for t in EVEN:
                    if pattern & (1 << t):
                        loads.update((2*a+(t&1), 2*b+((t>>1)&1), 2*c+(t>>2)))
        full = sum(n*(n-1)//2 for n in loads.values()) if all_collisions else None
        return deletions, collisions, full
