"""A bounded-degree signed four-row lift with one feasible matching per Boolean solution."""

from collections import defaultdict
from itertools import product

from affine_product_side_search import solve_rows
from matching_errors_in_four_lift_quartets import TwinDifferences
from matching_offsets_on_four_lift_components import odd_address, parity


EVEN = (0, 3, 5, 6)


def clean_module_groups(module):
    side = len(module[0])
    for a, b in product(range(side), repeat=2):
        if a != b:
            yield (module[0][a], module[1][b], module[2][(2*b-a) % side]), 0


class MatchingCircuitLift:
    """Each gate (x,y,z,c) imposes z=c XOR (x AND y). Wire zero supplies a constant zero."""

    def __init__(self, gates):
        self.gates = tuple(tuple(g) for g in gates)
        if not self.gates or any(len(g) != 4 or any(type(v) is not int or v < 0 for v in g)
                                 or g[3] > 1 for g in self.gates):
            raise ValueError("expected a nonempty collection of binary AND/NAND constraints")
        self.labels = [w for x, y, z, c in self.gates for w in (0, x, 0, y, z, z)]
        self.occurrences = defaultdict(list)
        self.modules = []
        for m, w in enumerate(self.labels):
            self.occurrences[w].append(m)
            self.modules.append([[15*m + 5*s + i for i in range(5)] for s in range(3)])
        self._connect_wires()
        original = sorted({i for mod in self.modules for side in mod for i in side})
        compact = {i: j for j, i in enumerate(original)}
        self.fibers = len(original)
        self.modules = [[[compact[i] for i in side] for side in mod] for mod in self.modules]
        self.base = []
        self.crossings = {}
        self.first_group = []
        for gate, (_, _, _, invert) in enumerate(self.gates):
            start = 6 * gate
            for mod in self.modules[start:start+6]:
                self.base.extend(clean_module_groups(mod))
            used = [0] * 6
            self.first_group.append(len(self.base))
            for i, j in product(range(2), repeat=2):
                relative = (i, 2+j, 4+(i^j))
                modules = tuple(start + m for m in relative)
                key = tuple(self.modules[start+m][s][used[m]] for s, m in enumerate(relative))
                for m in relative:
                    used[m] += 1
                initial = 5 if i == j == 0 else 0
                rhs = (1 << initial) ^ (0x69 if i == j == 0 and invert else 0)
                self.crossings[len(self.base)] = initial, modules
                self.base.append((key, rhs))

    def _connect_wires(self):
        self.predecessor = {}
        for path in self.occurrences.values():
            for a, b in zip(path, path[1:]):
                shore = next(i for i in range(3) if i not in ((a % 6)//2, (b % 6)//2))
                self.modules[b][shore][4] = self.modules[a][shore][3]
                self.predecessor[b] = a, shore

    def signed_rows(self, also_perfect=0):
        """Make raw zero and the supplied raw word satisfy every literal OR row."""
        for g, (key, rhs) in enumerate(self.base):
            for t in EVEN:
                sites = tuple(2*f + ((t >> j) & 1) for j, f in enumerate(key))
                forbidden = sum(((also_perfect >> p) & 1) << j for j, p in enumerate(sites))
                choices = (3, 5, 6) if (rhs >> t) & 1 else (1, 2, 4, 7)
                valid = [v for v in choices if v != forbidden]
                corner = valid[(g+t) % len(valid)]
                yield tuple((p+1) * (-1 if (corner >> j) & 1 else 1)
                            for j, p in enumerate(sites))

    def values_ok(self, values):
        return (all(values[v] in (0, 1) for v in self.occurrences) and values[0] == 0
                and all(values[z] == (c ^ (values[x] & values[y])) for x, y, z, c in self.gates))

    def matching(self, values):
        """The site-disjoint local list for any wire valuation, including rejected values."""
        errors = []
        for g, (initial, modules) in self.crossings.items():
            d = sum(values[self.labels[m]] << j for j, m in enumerate(modules))
            errors.append(4*g + EVEN.index(odd_address(initial, d)))
        return tuple(errors)

    def extract(self, errors):
        """Decode and verify a wire valuation from received row indices alone on this print."""
        loc = {}
        for row in errors:
            if type(row) is not int or row < 0:
                raise ValueError("invalid row index")
            g, j = divmod(row, 4)
            if g in loc or g not in self.crossings:
                raise ValueError("unexpected or repeated marked group")
            loc[g] = EVEN[j]
        if len(loc) != len(self.crossings):
            raise ValueError("an odd group is missing its error")
        ids = {w: i for i, w in enumerate(self.occurrences)}
        differences = TwinDifferences(len(ids))
        for g, (initial, modules) in self.crossings.items():
            a, b, c = (ids[self.labels[m]] for m in modules)
            delta = loc[g] ^ initial
            differences.relate(a, b, (delta >> 2) & 1)
            differences.relate(a, c, (delta >> 1) & 1)
        root, zero = differences.find(ids[0])
        values = {}
        for w, i in ids.items():
            other, bit = differences.find(i)
            if other != root:
                raise ArithmeticError("some wire did not meet the reference")
            values[w] = bit ^ zero
        if not self.values_ok(values):
            raise ValueError("the globally corrected high equations are inconsistent")
        return values

    def _gate_exports(self, values, common, equations_per_gate):
        exports = []
        for gate, first in enumerate(self.first_group):
            equations = []
            for g in range(first, first+equations_per_gate):
                _, modules = self.crossings[g]
                d = sum((values[self.labels[m]] ^ common) << j for j, m in enumerate(modules))
                rhs = self.base[g][1]
                high = int(sum(((rhs >> t) & 1) ^ parity(t & d) for t in EVEN) > 2)
                equations.append((sum(1 << (m-6*gate) for m in modules), high))
            solution = solve_rows(equations, 6)
            if solution is None:
                raise ArithmeticError("a satisfied gate did not lift")
            exports.extend((solution[0] >> i) & 1 for i in range(6))
        return exports

    def raw_witness(self, values, common=0):
        """Choose the high bits gate by gate, then join both raw sites at each wire seam."""
        if common not in (0, 1) or not self.values_ok(values):
            raise ValueError("a satisfying wire assignment is required")
        exports = self._gate_exports(values, common, 4)
        highs = [[None]*3 for _ in self.modules]
        bits = 0
        for wire, path in self.occurrences.items():
            for m in path:
                active = (m % 6) // 2
                highs[m][active] = exports[m]
                if m in self.predecessor:
                    previous, shore = self.predecessor[m]
                    highs[m][shore] = highs[previous][shore]
                else:
                    shore = (active+1) % 3
                    highs[m][shore] = 0
                highs[m][3-active-shore] = highs[m][active] ^ highs[m][shore]
                for side, cells in enumerate(self.modules[m]):
                    a = highs[m][side]
                    pair = a | ((a ^ values[wire] ^ common) << 1)
                    for f in cells:
                        bits |= pair << (2*f)
        return bits


def guarded_cnf(clauses, variables, padding):
    """Return the always-feasible lift, sentinel row, and a circuit evaluator for its free inputs."""
    if type(variables) is not int or type(padding) is not int or min(variables, padding) < 0:
        raise ValueError("expected nonnegative variable and padding counts")
    flag = variables + padding + 1
    next_wire = flag + 1
    gates = []
    computed = []
    negations = {}
    def gate(x, y, c):
        nonlocal next_wire
        z = next_wire
        next_wire += 1
        gates.append((x, y, z, c))
        computed.append((x, y, z, c))
        return z
    def negate(x):
        if x not in negations:
            negations[x] = gate(x, x, 1)
        return negations[x]
    off = negate(flag)
    for w in range(1, flag):
        gates.append((off, w, 0, 0))
    for clause in clauses:
        if any(type(lit) is not int or not 1 <= abs(lit) <= variables for lit in clause):
            raise ValueError("a literal lies outside the supplied CNF variable set")
        fail = flag
        for lit in clause:
            fail = gate(fail, negate(lit) if lit > 0 else -lit, 0)
        gates.append((fail, fail, 0, 0))
    gates.append((flag, flag, flag, 0))
    lift = MatchingCircuitLift(gates)
    sentinel = 4 * lift.first_group[-1] + EVEN.index(6)
    def valuation(free_word):
        values = {0: 0, **{w: (free_word >> (w-1)) & 1 for w in range(1, flag+1)}}
        for x, y, z, c in computed:
            values[z] = c ^ (values[x] & values[y])
        return values
    return lift, sentinel, valuation
