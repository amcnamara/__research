"""Joint sign rounding of the three signed pair blocks of a printed tripartite source."""

from itertools import combinations

import numpy as np

from signed_literal_votes_on_matching_error_sources import MajorityParityRepair


class SignedPairStart:
    def __init__(self, rows, rng):
        self.repair = MajorityParityRepair(rows)
        self.vote = self.repair.literal_vote(rng)
        size = len(self.repair.names)
        first, second = self.repair.shifts[1:3]
        colors = [((first >> i) & 1, (second >> i) & 1) for i in range(size)]
        groups = sorted(({i for i, color in enumerate(colors) if color == c}
                         for c in set(colors)), key=min)
        if len(groups) != 3:
            raise ValueError("expected the three whole-shore kernel classes")
        self.shores = tuple(tuple(sorted(group)) for group in groups)
        shore = {i: j for j, group in enumerate(self.shores) for i in group}
        self.blocks = np.zeros((8, size, size), dtype=np.int64)
        for row in self.repair.rows:
            sites = sorted((abs(lit) - 1, int(lit < 0)) for lit in row)
            mask = sum((bit ^ ((self.vote >> i) & 1)) << shore[i] for i, bit in sites)
            for (i, _), (j, _) in combinations(sites, 2):
                sign = 1 - 2 * (((mask >> shore[i]) ^ (mask >> shore[j])) & 1)
                self.blocks[mask, i, j] += sign
                self.blocks[mask, j, i] += sign

    def matrix(self, corner, centered):
        data = (self.blocks.sum(axis=0) if corner is None else self.blocks[corner]).astype(float)
        if centered:
            for group in self.shores:
                indices = list(group)
                data[indices, :] -= data[indices, :].mean(axis=0)
            for group in self.shores:
                indices = list(group)
                data[:, indices] -= data[:, indices].mean(axis=1)[:, None]
        return data

    def directions(self, corner, centered):
        """Use the first nonzero coordinate projection for each extreme eigenspace."""
        matrix = self.matrix(corner, centered)
        values, vectors = np.linalg.eigh(matrix)
        tolerance = 1e-10 * max(1.0, max(abs(values)))
        for eigenvalue in (values[0], values[-1]):
            if abs(eigenvalue) <= tolerance:
                continue
            basis = vectors[:, abs(values - eigenvalue) <= tolerance]
            for row in basis:
                norm = np.linalg.norm(row)
                if norm > 1e-9:
                    direction = basis @ (row / norm)
                    break
            yield eigenvalue, direction

    def starts(self, direction):
        relative = sum(1 << i for i, value in enumerate(direction) if value < -1e-9)
        flips = [sum(1 << i for i in group) for group in self.shores]
        for orientation in range(8):
            word = self.vote ^ relative
            for j, mask in enumerate(flips):
                if orientation >> j & 1:
                    word ^= mask
            yield word

    def centered_power_signs(self, corner, exponent):
        """Exact signs of the longest column of a centered integer matrix power."""
        if exponent < 1:
            raise ValueError("use a positive integer exponent")
        side = len(self.shores[0])
        if any(len(group) != side for group in self.shores):
            raise ValueError("integer centering here assumes equally sized shores")
        projection = side * np.eye(3*side, dtype=object)
        for group in self.shores:
            projection[np.ix_(group, group)] -= 1
        matrix = projection @ self.blocks[corner].astype(object) @ projection
        columns = np.linalg.matrix_power(matrix, exponent)
        index = max(range(3*side), key=lambda i: sum(v*v for v in columns[:, i]))
        return tuple((value > 0) - (value < 0) for value in columns[:, index])
