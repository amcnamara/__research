"""Random combinations of the homogeneous anchor rows of the ternary matrix.

The caller draws one private mask per actual residual row and keeps it fixed
across all subsequent reads. No per-query rerandomization. Only the rows
on mandatory points and extra old-zero anchors are used for masking.
"""

from dataclasses import dataclass

import numpy as np
from normalized_demand_rows_with_one_private_multiplier import (
    Products,
    interpolation,
    inverse,
    reciprocal,
)


@dataclass
class AnchorChecks:
    layer: object
    anchors: dict
    coordinates: np.ndarray
    masks: np.ndarray
    projections: np.ndarray
    known_checks: tuple

    @classmethod
    def build(cls, layer, V, primary, extra, partial):
        """Mask generators on the anchor columns only.

        primary and extra are disjoint, ordered maps from old-zero
        indices to public multipliers. V takes raw digits to the
        upper symbol. Columns need not form a coordinate projection.
        """
        s = layer.size
        K = len(primary) - 1
        if not (
            layer.q == 3
            and 0 < K
            and K + bool(partial) <= layer.degree_bound
            and not primary.keys() & extra.keys()
            and 0 <= partial < s
        ):
            raise ValueError("unexpected anchor layout")
        anchors = {**primary, **extra}
        if any(
            i not in range(layer.blocks) or len(a) != s or not any(a) for i, a in anchors.items()
        ):
            raise ValueError("invalid point or multiplier")
        V = np.asarray(V, dtype=np.int64)
        if not np.array_equal(V @ np.array(layer.lifts).T % 3, np.eye(s, dtype=np.int64)):
            raise ValueError("upper lift must be a right inverse")
        m = V.shape[1]
        coords = np.array([i * m + j for i in anchors for j in range(m)])
        points, top = interpolation(layer, tuple(primary))
        B = Products(layer)
        P = np.zeros((layer.blocks + 1, s, len(coords)), dtype=np.int64)
        for j, a in enumerate(primary.values()):
            b = reciprocal(layer, a)
            for i, row in enumerate((*points, top)):
                P[i, :, j * m : (j + 1) * m] = B(layer.mul(row[j], b)) @ V % 3
        equations = [P[-1, partial:]]
        for j, (i, a) in enumerate(extra.items(), start=len(primary)):
            eq = -B(a) @ P[i]
            eq[:, j * m : (j + 1) * m] += V
            equations.append(eq % 3)
        # Rows of a legal word for each constant polynomial.
        constants = tuple(
            tuple(x for a in anchors.values() for x in layer.lift(layer.mul(a, layer.vector(3**u))))
            for u in range(s)
        )
        masks = np.vstack(equations)
        assert not np.any(masks @ np.array(constants).T % 3)
        return cls(layer, anchors, coords, masks, P[:-1], constants)

    def at(self, i, a):
        """Multiplier-dependent part of all upper digit rows on these columns."""
        return -Products(self.layer)(a) @ self.projections[i] % 3

    def recover(self, digit, partial_row):
        """Take one masked row on anchors, minus the known additive part."""
        s = self.layer.size
        B = Products(self.layer)
        pairing = np.array([B(self.layer.vector(3**j))[digit] for j in range(s)])
        values = -np.array(self.known_checks) @ np.asarray(partial_row) % 3
        answer = tuple(map(int, inverse(3, pairing) @ values % 3))
        if not any(answer):
            raise ValueError("unexpected zero")
        return answer


def emit(rows, code, allocation, draw, *, first_top):
    """Realize the prescribed elementary row operations. No row reordering.

    allocation supplies all multipliers. draw[signed_row,mask_generator]
    has one ternary entry for each pair. first_top is the public starting
    address of the homogeneous top rows. Return the actual matrix and the
    lists of affected and added rows used by the inverse check.
    """
    if (
        rows.q != 3
        or rows.upper != code.layer
        or any(allocation[j] != a for j, a in code.anchors.items())
    ):
        raise ValueError("wrong anchor parameters")
    public = [(i, a) for i, a in rows.mandatory if i in code.anchors]
    if list(code.anchors.items())[: len(public)] != public:
        raise ValueError("primary order changes")
    extra = [i for i in code.anchors if i in rows.private]
    hidden = [i for i in rows.private if i not in code.anchors]
    s = rows.upper.size
    fresh = [rows.private[i] + u for i in extra for u in range(s)]
    target = [rows.private[i] + u for i in hidden for u in range(s)]
    draw = np.asarray(draw, dtype=np.int64)
    if draw.shape != (len(target), len(code.masks)):
        raise ValueError("need one mask vector per private row")
    matrix = rows.assemble(allocation)
    # Check the added anchors really give residuals with old value zero.
    dense = np.zeros((len(code.masks), matrix.shape[1]), dtype=np.int64)
    dense[:, code.coordinates] = code.masks
    if not np.array_equal(matrix[fresh], dense[len(dense) - len(fresh) :]):
        raise ValueError("extra points are not old-zero rows")
    prefix = len(dense) - len(fresh)
    if (
        not 0 < prefix <= s
        or first_top < 0
        or not np.array_equal(rows.evaluations[-1, s - prefix :], dense[:prefix])
        or not np.array_equal(rows.public[first_top : first_top + prefix], dense[:prefix])
    ):
        raise ValueError("mismatched leading coefficient")
    matrix[np.ix_(target, code.coordinates)] = (
        matrix[np.ix_(target, code.coordinates)] + draw @ code.masks
    ) % 3
    return matrix, target, fresh
