"""Evaluate, tune and deterministically round noisy signed row-basis interpolation."""

from collections import Counter
from fractions import Fraction

from canceling_unobserved_star_components_in_activity_polynomials import ActivityComponents
from shortened_currents_and_sampled_star_equations import native_opposite_word
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row
from synthesizing_pauli_clause_updates import binary_system, parity


class BasisReliability:
    def __init__(self, rows, target, variables, order=None):
        self.rows = tuple(rows)
        rows = self.rows
        self.variables = variables
        if any(row < 0 or row.bit_length() > variables for row in self.rows):
            raise ValueError("row outside the exterior register")
        if target < 0 or target >> len(rows):
            raise ValueError("target outside the row register")
        if order is None:
            multiplicity = Counter(self.rows)
            order = sorted(range(len(rows)), key=lambda i: (multiplicity[rows[i]], rows[i], i))
        else:
            order = tuple(order)
            if set(order) != set(range(len(rows))) or len(order) != len(rows):
                raise ValueError("the order must contain every row exactly once")
        reduction = {}
        self.basis = []
        self.basis_target = 0
        for i in order:
            residual, used = reduce_row(rows[i], reduction)
            if residual:
                j = len(self.basis)
                reduction[residual.bit_length()-1] = residual, used ^ (1 << j)
                self.basis.append(rows[i])
                self.basis_target |= ((target >> i) & 1) << j
        self.supports = [reduce_row(row, reduction)[1] for row in rows]
        self.signs = [(-1)**(((target >> i) & 1) ^ parity(mask & self.basis_target))
                      for i, mask in enumerate(self.supports)]
        self.counts = Counter()
        for sign, mask in zip(self.signs, self.supports, strict=True):
            self.counts[mask.bit_count()] += sign

    def score_polynomial(self, z):
        """Expected signed sum of all rows, with independent basis-spin means z."""
        return sum(count*z**size for size, count in self.counts.items())

    def tune(self):
        degree = max((size for size, count in self.counts.items() if count), default=0)
        if degree <= 2:
            candidates = [Fraction(0), Fraction(1)]
            if self.counts[2] < 0:
                vertex = Fraction(-self.counts[1], 2*self.counts[2])
                if 0 < vertex < 1:
                    candidates.append(vertex)
        else:
            # Adjacent grid points differ in total expected signed score by at most 1/2.
            mesh = 2*len(self.basis)*len(self.rows)
            candidates = (Fraction(i, mesh) for i in range(mesh+1))
        return max(candidates, key=self.score_polynomial)

    def deterministic_word(self, z):
        if not 0 <= z <= 1:
            raise ValueError("reliability must lie in the unit interval")
        relative_flips = 0
        r = len(self.basis)
        powers = [z**k for k in range(r+1)]
        for i in range(r):
            gain = 0
            for mask, sign in zip(self.supports, self.signs, strict=True):
                if (mask >> i) & 1:
                    gain += sign*(-1)**parity(mask & relative_flips)*powers[(mask >> (i+1)).bit_count()]
            if gain < 0:
                relative_flips |= 1 << i
        labels = self.basis_target ^ relative_flips
        word, _ = binary_system([(row, (labels >> j) & 1) for j, row in enumerate(self.basis)],
                                self.variables)
        if word is None:
            raise ArithmeticError("independent basis labels had no preimage")
        achieved = sum(s*(-1)**parity(m & relative_flips)
                       for s, m in zip(self.signs, self.supports, strict=True))
        if achieved < self.score_polynomial(z):
            raise ArithmeticError("conditional rounding lowered the initial signed score")
        return word, achieved


def sparse_native_preimage(checks, rows, high):
    """Preserve the obtained parity profile using at most two site edits per component."""
    baseline = native_opposite_word(checks)
    if baseline is None or baseline[0]:
        return None
    _, raw = baseline
    sites = checks.sites
    initial = sum((1 ^ raw[v]) << i for i, v in enumerate(sites))
    scopes = list(dict.fromkeys(rows))
    components = ActivityComponents(scopes).component
    columns = {}
    for i in range(len(sites)):
        col = sum(((scope >> i) & 1) << j for j, scope in enumerate(scopes))
        columns.setdefault(col, i)
    difference = sum(parity(row & (initial ^ high)) << j for j, row in enumerate(scopes))
    edits = 0
    for j in range(len(scopes)):
        members = components[j]
        if j != members[0]:
            continue
        local = difference & sum(1 << k for k in members)
        if not local:
            continue
        if local in columns:
            edits ^= 1 << columns[local]
            continue
        for col, i in columns.items():
            if (col ^ local) in columns:
                edits ^= (1 << i) ^ (1 << columns[col ^ local])
                break
        else:
            return None
    adjusted = initial ^ edits
    if any(parity(row & (adjusted ^ high)) for row in scopes):
        raise ArithmeticError("local corrections changed the requested profile")
    cost, word = checks.round_word({v: 1+2*((adjusted >> i) & 1) for i, v in enumerate(sites)})
    return cost, word, edits.bit_count()
