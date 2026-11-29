"""Bounded original tree trials after integrating signed translations on a forest."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import SystemRandom

from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, DIGITS, quotient, suppress_regions,
)


class RigidForest:
    """All supported edge permutations on a rigid connection are signed translations."""

    def __init__(self, charges, edges):
        neighbors = {v: [] for v in charges}
        choices = {}
        frames = tuple(permutations(DIGITS))
        for e, matrix in edges.items():
            allowed = [f for f in frames if all(matrix[x][f[x]] for x in DIGITS)]
            if all(f[0] % 2 == f[2] % 2 for f in allowed):
                u, v = e
                neighbors[u].append((v, e))
                neighbors[v].append((u, e))
                choices[e] = allowed
        self.roots, self.order, self.parent = [], [], {}
        for root in charges:
            if root in self.parent:
                continue
            self.roots.append(root)
            self.parent[root] = None
            visit = [root]
            for v in visit:
                for w, e in neighbors[v]:
                    if w not in self.parent:
                        self.parent[w] = (v, e)
                        visit.append(w)
            self.order.extend(visit)
        tree = {record[1] for record in self.parent.values() if record is not None}
        self.variables = []
        self.vertex_index, self.edge_index = {}, {}
        beta = F(1)
        for v, noise in charges.items():
            self.vertex_index[v] = len(self.variables)
            self.variables.append(tuple(i for i in DIGITS if noise[i]))
            beta = min(beta, *(x for x in noise if x))
        for e, matrix in edges.items():
            self.edge_index[e] = len(self.variables)
            smallest = F(min(x for row in matrix for x in row if x))
            if e in tree:
                options = choices[e]
                beta = min(beta, smallest/len(options))
            else:
                options = [(i, j) for i, j in product(DIGITS, repeat=2) if matrix[i][j]]
                beta = min(beta, smallest/4)
            self.variables.append(tuple(options))
        self.chords = [e for e in edges if e not in tree]
        self.beta = beta
        self.lower = min(F(1), 4**(len(self.roots)-1)*beta**(3*len(self.roots)))

    def passes(self, assignment):
        total = {v: assignment[k] for v, k in self.vertex_index.items()}
        for e in self.chords:
            x, y = assignment[self.edge_index[e]]
            total[e[0]] += x
            total[e[1]] += y
        for v in reversed(self.order):
            if self.parent[v] is None:
                continue
            w, e = self.parent[v]
            frame = assignment[self.edge_index[e]]
            digit = -total[v] % 4
            total[w] += frame[digit] if v == e[0] else frame.index(digit)
        return all(total[v] % 4 == 0 for v in self.roots)

    def feasible(self):
        """A deterministic polynomial test for fixed rigid-component count."""
        baseline = [options[0] for options in self.variables]
        changeable = [j for j, options in enumerate(self.variables) if len(options) > 1]
        for size in range(min(3*len(self.roots), len(changeable))+1):
            for sites in combinations(changeable, size):
                for changed in product(*(self.variables[i][1:] for i in sites)):
                    trial = baseline.copy()
                    for i, value in zip(sites, changed):
                        trial[i] = value
                    if self.passes(trial):
                        return True
        return False


class RigidForestRootLaw(CertifiedTreeDraw):
    """Exact draws on a satisfiable input and bounded one-sided trials on any input."""

    def __init__(self, rows, *, names=None):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        original = quotient(self.law)
        self.forest = max((RigidForest(*original), RigidForest(*suppress_regions(*original))),
                          key=lambda f: f.lower)
        self.lower = self.forest.lower

    def bounded_draw(self, confidence_bits, rng=None):
        if type(confidence_bits) is not int or confidence_bits < 1:
            raise ValueError("confidence_bits must be a positive integer")
        rng = SystemRandom() if rng is None else rng
        attempts = -(-confidence_bits*self.lower.denominator // self.lower.numerator)
        for _ in range(attempts):
            values = self.law.tree_trial(rng.randrange(4) for _ in self.law.chords)
            if values is not None:
                return self.law.named_word(values, rng.getrandbits(len(self.law.padding)))
        return None
