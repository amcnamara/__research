"""Fit a binary-clause Gram matrix and return its rounded word on the original named fiber."""

from collections import Counter, defaultdict

import numpy as np

from one_exterior_parity_per_lifted_pivot import StarChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_imperfect_whole_star_fibers import BinaryFiber, basis_profile
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def merged_pivots(fiber):
    per_pivot = defaultdict(Counter)
    for p, f in fiber.clauses:
        per_pivot[abs(p)][p < 0, f] += 1
    representatives = {}
    weights = Counter()
    for p, clauses in per_pivot.items():
        key = tuple(sorted(clauses.items()))
        rep = representatives.setdefault(key, p)
        for (negative, f), weight in clauses.items():
            weights[-rep if negative else rep, f] += weight
    return weights


class BinaryGram:
    """Use the off-diagonal entries of a unit-diagonal Gram matrix as the SDP variables."""

    def __init__(self, weights, source_count):
        self.names = sorted({abs(v) for row in weights for v in row})
        self.index = {v: i for i, v in enumerate(self.names, 1)}
        self.total = sum(weights.values())
        if not self.total or source_count < self.total:
            raise ValueError("expected a nonempty residual within the original row count")
        self.tau = source_count / (160*self.total)
        self.size = 1+len(self.names)
        self.left, self.right = np.triu_indices(self.size, 1)
        positions = {(int(i), int(j)): k for k, (i, j) in enumerate(zip(self.left, self.right))}
        self.rows = np.zeros((len(weights), len(positions)))
        for row, ((a, b), weight) in enumerate(weights.items()):
            if a*b == 0 or abs(a) == abs(b) or weight <= 0:
                raise ValueError("expected proper weighted binary clauses")
            i, j = self.index[abs(a)], self.index[abs(b)]
            left, right = (1 if a > 0 else -1), (1 if b > 0 else -1)
            terms = ((0, i, -left/4), (0, j, -right/4), (i, j, left*right/4))
            for u, v, coefficient in terms:
                self.rows[row, positions[min(u, v), max(u, v)]] += coefficient
        self.mean_gradient = (np.array(list(weights.values()), dtype=float)/self.total) @ self.rows

    def fit(self, *, max_steps=400):
        """Numerical log-barrier fit. Accept only after testing every clause and the cost."""
        tolerance = 1 / (100*160**2)
        goal = self.tau**2 + tolerance
        x = np.zeros_like(self.mean_gradient)
        scale = 1.0
        i, j = self.left, self.right
        ii, ij = np.ix_(i, i), np.ix_(i, j)
        jj, ji = np.ix_(j, j), np.ix_(j, i)

        def interior(point):
            costs = 0.25 + self.rows @ point
            if min(costs) <= 0:
                return None
            gram = np.eye(self.size)
            gram[i, j] = gram[j, i] = point
            try:
                root = np.linalg.cholesky(gram)
            except np.linalg.LinAlgError:
                return None
            mean = 0.25 + self.mean_gradient @ point
            objective = scale*mean - sum(np.log(costs)) - 2*sum(np.log(np.diag(root)))
            return gram, root, costs, mean, objective

        for _ in range(max_steps):
            gram, root, costs, mean, objective = interior(x)
            if mean <= goal:
                return root
            inverse = np.linalg.inv(gram)
            scaled_rows = self.rows / costs[:, None]
            gradient = scale*self.mean_gradient - 2*inverse[i, j] - scaled_rows.sum(axis=0)
            hessian = 2*(inverse[ii]*inverse[jj] + inverse[ij]*inverse[ji]) + scaled_rows.T @ scaled_rows
            try:
                direction = np.linalg.solve(hessian, -gradient)
            except np.linalg.LinAlgError:
                return None
            descent = float(gradient @ direction)
            if -descent < 0.05:
                scale *= 4
                if scale > 64*(self.size+len(costs))/tolerance:
                    return None
                continue
            step = 1.0
            while step > 2**-48:
                candidate = interior(x+step*direction)
                if candidate is not None and candidate[-1] <= objective + step*descent/8:
                    break
                step /= 2
            else:
                return None
            x = x+step*direction
        return None

    def draw(self, factor, rng):
        scores = factor @ rng.standard_normal(factor.shape[1]) + factor @ factor[0] / self.tau
        return {name: int(scores[self.index[name]] >= 0) for name in self.names}


def robust_fiber_word(fiber, rng, *, trials=3, max_steps=400):
    if trials < 1:
        raise ValueError("expected at least one rounding draw")
    weights = merged_pivots(fiber)
    raw, cost, _ = fiber.round_flags()
    if not weights:
        return raw, cost, 0
    program = BinaryGram(weights, len(fiber.checks.model.rows))
    factor = program.fit(max_steps=max_steps)
    if factor is None:
        return raw, cost, 0
    for _ in range(trials):
        assignment = program.draw(factor, rng)
        flags = {-c: assignment.get(-c, 0) for c in fiber.checks.model.sites}
        candidate, price = fiber.from_flags(flags)
        if price <= cost:
            raw, cost = candidate, price
    return raw, cost, trials


def native_robust_word(printed, rng, *, trials=3, max_steps=400):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    checks = StarChecks(rows)
    center, _ = basis_profile(checks)
    raw, price, sampled = robust_fiber_word(BinaryFiber(checks, center), rng, trials=trials,
                                            max_steps=max_steps)
    return _physical_word(printed, rows, decorated, mapping, raw, price), price, sampled
