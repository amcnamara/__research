"""Recover a common binary phase from signed overlap votes and score the source clauses."""

from collections import Counter, defaultdict
from itertools import combinations

from conditional_implication_moments import solve_gf2
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


class PairWindows:
    def __init__(self, clauses, min_shared=5):
        if type(min_shared) is not int or min_shared < 1:
            raise ValueError("expected a positive shared-pair threshold")
        grouped = role_rows(clauses)
        partner = {}
        self.by_pair = defaultdict(list)
        self.rows = []
        for star in grouped.values():
            for row in star:
                _, a, b = row
                i, j = sorted((abs(a), abs(b)))
                if partner.setdefault(i, j) != j or partner.setdefault(j, i) != i:
                    raise ValueError("each exterior site must have only one observed partner")
                self.by_pair[i, j].append(row)
                self.rows.append(row)
        votes = defaultdict(Counter)
        for rows in self.by_pair.values():
            for left, right in combinations(rows, 2):
                key = tuple(sorted((abs(left[0]), abs(right[0]))))
                votes[key][odd_target(left) ^ odd_target(right)] += 1
        pivots = sorted(grouped)
        bit = {p: 1 << i for i, p in enumerate(pivots)}
        equations = [(bit[p] | bit[q], int(vote[1] > vote[0])) for (p, q), vote in votes.items()
                     if sum(vote.values()) >= min_shared and vote[0] != vote[1]]
        phase = solve_gf2(equations)
        if phase is None:
            raise ValueError("the strict overlap majorities have incompatible pivot phases")
        self.pivots = {p: int(bool(phase & mask)) for p, mask in bit.items()}
        self.differences = {}
        self.exceptions = 0
        for pair, rows in self.by_pair.items():
            counts = Counter(odd_target(r) ^ self.pivots[abs(r[0])] for r in rows)
            best = int(counts[1] > counts[0])
            self.differences[pair] = best
            self.exceptions += counts[1 - best]

    def conditioned(self, pivot, value, pair_bits):
        """A fair independent bit per pair implements the true conditional Gaussian law."""
        if pivot not in self.pivots or value not in (0, 1):
            raise ValueError("expected one named pivot and a binary observation")
        if pair_bits.keys() != self.by_pair.keys() or any(b not in (0, 1) for b in pair_bits.values()):
            raise ValueError("supply one bit per observed exterior pair")
        phase = value ^ self.pivots[pivot]
        word = {p: phase ^ v for p, v in self.pivots.items()}
        for pair, first in pair_bits.items():
            a, b = pair
            word[a], word[b] = first, first ^ self.differences[pair] ^ phase
        return word

    def construct(self):
        """Minimize each independent pair conditional on either global orientation."""
        candidates = []
        for phase in (0, 1):
            pivots = {p: phase ^ value for p, value in self.pivots.items()}
            outside = {}
            for pair, rows in self.by_pair.items():
                a, b = pair
                difference = self.differences[pair] ^ phase
                costs = [0, 0]
                for p, x, y in rows:
                    if pivots[abs(p)] != (p < 0):
                        continue
                    for u in (0, 1):
                        x_value = u ^ (difference if abs(x) == b else 0)
                        y_value = u ^ (difference if abs(y) == b else 0)
                        costs[u] += int(x_value == (x < 0) and y_value == (y < 0))
                best = int(costs[1] < costs[0])
                outside[a], outside[b] = best, best ^ difference
            word = optimal_word(self.rows, outside)
            candidates.append((loss(self.rows, word), word))
        score, word = min(candidates, key=lambda item: item[0])
        if 4 * score > self.exceptions:
            raise ArithmeticError("the conditional word exceeded its measured parity budget")
        return score, word


def native_word(printed, min_shared=5):
    printed = tuple(printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    model = PairWindows(source, min_shared)
    score, raw = model.construct()
    return _physical_word(printed, source, decorated, mapping, raw, score), score, model.exceptions
