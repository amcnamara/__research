"""Remove signed four-clause cube caps; keep named-bit readouts, unary pins and activities."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations

from certified_phases_of_unrefined_planar_cubic_sat import PhaseKernel
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes


@dataclass(frozen=True)
class Cap:
    center: int
    ring: tuple
    around: tuple
    exterior: tuple


def cap_stars(rows):
    """Find every four-row cap with three distinct exterior names on a proper cubic input."""
    by_pair = defaultdict(list)
    occurrences = Counter(abs(v) for row in rows.values() for v in row)
    for j, row in rows.items():
        for pair in combinations(sorted(map(abs, row)), 2):
            by_pair[pair].append(j)
    found = []
    for j, row in rows.items():
        if any(occurrences[abs(v)] != 3 for v in row):
            continue
        around, exterior = [], []
        names = set(map(abs, row))
        for i in range(3):
            pair = tuple(sorted((abs(row[(i+1) % 3]), abs(row[(i+2) % 3]))))
            others = [k for k in by_pair[pair] if k != j]
            if len(others) != 1:
                break
            side = others[0]
            third = [v for v in rows[side] if abs(v) not in names]
            if len(third) != 1:
                break
            around.append(side)
            exterior.append(third[0])
        if len(set(around)) == 3 and len({abs(v) for v in exterior}) == 3:
            found.append(Cap(j, row, tuple(around), tuple(exterior)))
    return found


def boundary_words(cap, rows):
    """Map the selected center position to the required signed exterior literal truths."""
    allowed = {}
    for choice in range(3):
        bits = {abs(v): int(i == choice) ^ (v < 0) for i, v in enumerate(cap.ring)}
        needed = tuple(1-sum(bits[abs(v)] ^ (v < 0) for v in rows[k] if abs(v) in bits)
                       for k in cap.around)
        if min(needed) >= 0:
            allowed[choice] = needed
    return allowed


class CapReduction:
    def __init__(self, rows, strategy='parallel'):
        if strategy not in ('parallel', 'first', 'last'):
            raise ValueError("unknown reduction order")
        live = {j: tuple(row) for j, row in enumerate(rows)}
        occurrences = Counter(abs(v) for row in live.values() for v in row)
        if (not live or 0 in occurrences or set(occurrences.values()) != {3}
                or any(len(row) != 3 or len(set(map(abs, row))) != 3 for row in live.values())):
            raise ValueError("expected proper cubic ternary rows")
        self.names = tuple(sorted(occurrences))
        self.rounds = []
        self.impossible = False
        self.readout, self.pins = {}, {}
        pending, links = [], []
        while True:
            caps = cap_stars(live)
            if not caps:
                break
            if strategy != 'parallel':
                caps = [caps[0 if strategy == 'first' else -1]]
            self.rounds.append(len(caps))
            for cap in caps:
                allowed = boundary_words(cap, live)
                if not allowed:
                    self.impossible = True
                    self.rows = ()
                    return
                seed, word = next(iter(allowed.items()))
                gauge = tuple(value ^ (i == seed) for i, value in enumerate(word))
                effective = tuple(-v if g else v for v, g in zip(cap.exterior, gauge))
                for i, (inner, outer) in enumerate(zip(cap.ring, effective)):
                    links.append((abs(inner), abs(outer), (inner < 0) ^ (outer < 0)))
                    if i not in allowed:
                        pending.append((abs(outer), int(outer < 0)))
                for side in cap.around:
                    del live[side]
                live[cap.center] = effective
        self.rows = tuple(live.values())
        survivors = sorted({abs(v) for row in self.rows for v in row})
        self.readout = {v: (v, 0) for v in survivors}
        for inner, outside, flip in reversed(links):
            root, rem = self.readout[outside]
            self.readout[inner] = root, int(rem ^ flip)
        for v, value in pending:
            root, flip = self.readout[v]
            bit = value ^ flip
            if root in self.pins and self.pins[root] != bit:
                self.impossible = True
            self.pins[root] = bit
        self.survivors = tuple(survivors)
        index = {v: j for j, v in enumerate(survivors, 1)}
        numbered = [tuple(index[abs(v)] if v > 0 else -index[-v] for v in row) for row in self.rows]
        self.kernel = PhaseKernel(numbered)

    def solve(self, weights=None, modulus=None, witness=False):
        """Return the received named-word scalar and optionally an independent feasibility witness."""
        if self.impossible:
            return 0, None
        pairs = {v: [1, 1] for v in self.survivors}
        if weights is not None:
            for v, (root, flip) in self.readout.items():
                for bit in range(2):
                    product = pairs[root][bit] * weights[v][bit ^ flip]
                    pairs[root][bit] = product if modulus is None else product % modulus
        masks = [tuple(int(v not in self.pins or self.pins[v] == bit) for bit in range(2))
                 for v in self.survivors]
        activity = [pairs[v] for v in self.survivors]
        if weights is None and modulus is None:
            scalar, word, _ = self.kernel.solve(witness=witness, allowed=masks)
        else:
            scalar = self.kernel.solve(activity, modulus, allowed=masks)[0]
            word = self.kernel.solve(witness=True, allowed=masks)[1] if witness else None
        if word is None:
            return scalar, None
        assignment = dict(zip(self.survivors, word))
        return scalar, {v: assignment[root] ^ flip for v, (root, flip) in self.readout.items()}


class PrismCaps:
    """Positive ten-prism terminal patches with no cube cap on either shore."""

    def __init__(self, rows, length):
        if length < 1:
            raise ValueError("at least one ring separates the prism from every original port")
        self.stack = ClauseTubes(rows, length)
        self.old = self.stack.old
        self.rows = list(self.stack.rows)
        last = len(self.rows)
        for j, layers in enumerate(self.stack.rings):
            cap = (j+1)*(3*length+1)-1
            boundary = layers[-1]
            patch = []
            for start in range(10):
                three = tuple((start+k) % 10 for k in range(3))
                if 0 in three:
                    missing, = set(range(3))-{k % 3 for k in three if k}
                    patch.append(tuple(last+k if k else boundary[missing] for k in three))
                else:
                    patch.append(tuple(last+k for k in three))
            self.rows[cap] = patch[0]
            self.rows.extend(patch[1:])
            last += 9
        self.rows = tuple(self.rows)

    def extend(self, word):
        result = list(self.stack.extend(word))
        for layers in self.stack.rings:
            boundary = tuple(result[v-1] for v in layers[-1])
            phase = boundary if any(boundary) else (1, 0, 0)
            result.extend(phase[k % 3] for k in range(1, 10))
        return tuple(result)


def local_index(scope, bits):
    return sum(bits[abs(v)] << i for i, v in enumerate(scope))


class CapLoss:
    """Exact ternary cost tables and attaining raw-word extensions on the surviving sites."""

    def __init__(self, rows, costs=None):
        live = {j: tuple(row) for j, row in enumerate(rows)}
        if any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in live.values()):
            raise ValueError("expected proper signed ternary rows")
        if costs is None:
            costs = [tuple(int(sum(((word >> i) & 1) ^ (v < 0) for i, v in enumerate(row)) != 1)
                           for word in range(8)) for row in live.values()]
        if len(costs) != len(live) or any(len(table) != 8 for table in costs):
            raise ValueError("expected an eight-entry raw-bit table for each proper row")
        tables = dict(enumerate(costs))
        self.trace = []
        while caps := cap_stars(live):
            for cap in caps:
                outer = tuple(map(abs, cap.exterior))
                inner = tuple(map(abs, cap.ring))
                rows_used = (cap.center, *cap.around)
                best, attaining = [], []
                for fixed in range(8):
                    bits = {v: (fixed >> i) & 1 for i, v in enumerate(outer)}
                    options = []
                    for choice in range(8):
                        bits.update((v, (choice >> i) & 1) for i, v in enumerate(inner))
                        options.append(sum(tables[j][local_index(live[j], bits)] for j in rows_used))
                    value = min(options)
                    best.append(value)
                    attaining.append(options.index(value))
                for row in cap.around:
                    del live[row], tables[row]
                live[cap.center], tables[cap.center] = outer, best
                self.trace.append((outer, inner, attaining))
        self.remaining = [(scope, tables[j]) for j, scope in live.items()]
        self.sites = tuple(sorted({abs(v) for row in live.values() for v in row}))

    def extend(self, fixed):
        word = dict(fixed)
        value = sum(table[local_index(row, word)] for row, table in self.remaining)
        for outer, inner, attaining in reversed(self.trace):
            selected = attaining[local_index(outer, word)]
            word.update((v, (selected >> i) & 1) for i, v in enumerate(inner))
        return value, word
