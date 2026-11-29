"""Disjoint four-corner copies with identical native weights on all matching words."""

from itertools import product

from boolean_gates_in_four_lift_matchings import EVEN, MatchingCircuitLift, guarded_cnf


class FlatMatchingCircuitLift(MatchingCircuitLift):
    """Use nine coordinates per clean shore and four separate copies of each crossing."""

    def __init__(self, gates):
        # The wire paths, their passive gluing shores, and the gate interfaces
        # are those of the existing compiler. Replace its coordinate geometry.
        super().__init__(gates)
        modules = [[[27*m + 9*shore + i for i in range(9)] for shore in range(3)]
                   for m in range(len(self.labels))]
        for current, (previous, shore) in self.predecessor.items():
            modules[current][shore][8] = modules[previous][shore][7]
        used = sorted({f for module in modules for shore in module for f in shore})
        compact = {f: i for i, f in enumerate(used)}
        self.modules = [[[compact[f] for f in shore] for shore in module]
                        for module in modules]
        self.fibers = len(used)
        # The first two fibers on the active first shore occur in clone zero.
        public_ones = {f for m, module in enumerate(self.modules) if m % 6 in (0, 1)
                       for f in module[0][:2]}
        self.public_word = sum(3 << (2*f) for f in public_ones)
        self.base = []
        self.crossings = {}
        self.first_group = []
        self.corners = []
        for gate, (_, _, _, invert) in enumerate(self.gates):
            start = 6*gate
            for module in self.modules[start:start+6]:
                triples = [(module[0][i], module[1][j], module[2][(2*j-i) % 9])
                           for i, j in product(range(9), repeat=2) if i != j]
                triples.sort(key=lambda key: key[0] not in public_ones)
                for index, key in enumerate(triples):
                    self.base.append((key, 0))
                    # At most sixteen triples see a public one. Their corner
                    # has its first bit zero and so gives two true literals.
                    corner = (2, 1, 4, 7)[index // 18]
                    self.corners.append((corner,)*4)
            self.first_group.append(len(self.base))
            active_index = [0]*6
            for clone in range(4):
                for i, j in product(range(2), repeat=2):
                    relative = (i, 2+j, 4+(i ^ j))
                    module_ids = tuple(start+m for m in relative)
                    key = tuple(self.modules[start+m][shore][active_index[m]]
                                for shore, m in enumerate(relative))
                    for m in relative:
                        active_index[m] += 1
                    exceptional = i == 0 and j == 0
                    initial = 5 if exceptional else 0
                    rhs = (1 << initial) ^ (0x69 if exceptional and invert else 0)
                    self.crossings[len(self.base)] = initial, module_ids
                    self.base.append((key, rhs))
                    choices = [(0, 3, 5, 6) if rhs >> t & 1 else (7, 1, 2, 4)
                               for t in EVEN]
                    self.corners.append(tuple(allowed[clone] for allowed in choices))

    def signed_rows(self):
        """The received literal clauses. Mask bit j is the sign of shore j."""
        for (key, _), corners in zip(self.base, self.corners, strict=True):
            for t, corner in zip(EVEN, corners, strict=True):
                yield tuple((2*f + ((t >> j) & 1) + 1) * (-1 if corner >> j & 1 else 1)
                            for j, f in enumerate(key))


def flat_guarded_cnf(clauses, variables, padding):
    """Compile the original guarded circuit using the flattened native literal weights."""
    ordinary, _, valuation = guarded_cnf(clauses, variables, padding)
    lift = FlatMatchingCircuitLift(ordinary.gates)
    sentinel = 4*lift.first_group[-1] + EVEN.index(6)
    return lift, sentinel, valuation
