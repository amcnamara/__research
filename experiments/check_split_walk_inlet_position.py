"""Verify native inlet-position windows, literal transition rates and access distances."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from matched_cell_renewals_in_the_split_walk import MatchedCells, observed_renewals
from split_core_passage_transcript import loss_at, row_test
from split_walk_inlet_position import STATES, certify_window, distance_to_inlet_words, inlet_word, receiver_rows
from walking_after_mandatory_occurrence_splitting import SplitRows


def hamming_rates():
    neutral = work = 0
    for x, y in product(range(4), repeat=2):
        distance = (x ^ y).bit_count()
        def moves(z):
            return (0, 3) if z == 1 else (z, z)
        drift = sum((a ^ b).bit_count() - distance for a, b in zip(moves(x), moves(y)))
        assert drift == (-2 if {x, y} == {1, 2} else 0)
        neutral += 1
    for false, x, y in product(range(8), repeat=3):
        distance = (x ^ y).bit_count()
        drift = 0
        for slot in range(3):
            a = x ^ ((1 << slot) if x == false else 0)
            b = y ^ ((1 << slot) if y == false else 0)
            drift += (a ^ b).bit_count() - distance
        assert drift == (3 - 2*distance if (x == false) != (y == false) else 0)
        assert drift <= distance
        work += 1
    return neutral, work


class PrintedStars:
    def __init__(self, k):
        self.k = k
        self.model = SplitRows(frontend(k, oriented_graph(k, Random(76111))))
        model = self.model
        self.work = list(map(row_test, model.effective[:model.work_count]))
        self.printed = list(map(row_test, model.printed))
        self.effective = list(map(row_test, model.effective))
        lookup = {v: (old, i) for old, fiber in model.fibers.items() for i, v in enumerate(fiber)}
        self.boundary = {model.fibers[p][j] for p in range(1, 2*k + 1) for j in (4, 6)}
        self.satellites = {}
        for row in model.effective[:model.work_count]:
            tail = -row[0]
            if tail not in lookup:
                continue
            name, outlet = lookup[tail]
            if not 2*k < name <= 4*k or name % 2 != 1:
                continue
            q = (name - 1)//2 - k
            positions = [lookup[v] for v in row[1:]]
            assert outlet in (4, 5)
            assert all(slot == 3 + 2*(outlet - 4) for _, slot in positions)
            self.satellites[q, outlet - 4] = [[v - 1 for v in model.fibers[p][j:j+2]]
                                               for p, j in positions]
        assert len(self.satellites) == 2*k

    def raw(self, q, state, colors):
        word, *lengths = state
        fiber = self.model.fibers[2*(self.k + q) + 1]
        value = sum(((word >> i) & 1) << (v - 1) for i, v in enumerate(fiber))
        for lane, (length, color) in enumerate(zip(lengths, colors)):
            slots = self.satellites[q, lane][color]
            value |= sum(1 << i for i in slots[:length])
        return value

    def literal_controls(self):
        row_counts, rewards = receiver_rows()
        count = outcome_count = 0
        q = 0
        codes = {self.raw(q, st, colors): i for i, st in enumerate(STATES)
                 for colors in product(range(2), repeat=2)}
        for raw, i in codes.items():
            expected = dict(row_counts[i])
            expected.pop(i, None)
            moves = Counter()
            different = 0
            for row, (mask, false) in zip(self.model.effective, self.effective):
                native = raw & mask == false
                cut = len(row) == 2 and -row[0] in self.boundary
                for slot, v in enumerate(row):
                    bit = 1 << (abs(v) - 1)
                    shadow = native if not cut else slot == 0 and bool(raw & bit)
                    if shadow:
                        moves[codes[raw ^ bit]] += 1
                    different += native != shadow
                    outcome_count += 1
            assert different == rewards[i][3]
            assert dict(moves) == expected
            assert loss_at(self.effective, raw) == rewards[i][0]
            assert loss_at(self.printed, raw) == rewards[i][0]
            count += 1
        return count, outcome_count

    def collisions(self):
        rng = Random(5934)
        _, rewards = receiver_rows()
        for _ in range(600):
            choices = [rng.randrange(len(STATES)) for _ in range(self.k)]
            raw = 0
            for q, i in enumerate(choices):
                colors = rng.randrange(2), rng.randrange(2)
                raw |= self.raw(q, STATES[i], colors)
            collisions = 0
            for p in range(1, 2*self.k + 1):
                first, second = self.model.fibers[p][4:6]
                collisions += ((raw >> (first - 1)) & 1) * ((raw >> (second - 1)) & 1)
            predicted = sum(rewards[i][0] for i in choices) - collisions
            assert loss_at(self.printed, raw) == predicted == loss_at(self.effective, raw)
        return 600


def access_checks(stars):
    model, k = stars.model, stars.k
    rng = Random(1370)
    x0 = canonical(model, k)
    candidates = 0
    for slot in (0, 3):
        for s in range(k + 1):
            targets = [inlet_word(model, k, picked, slot, dummy)
                       for picked in combinations(range(k), s)
                       for size in range(k + 1) for dummy in combinations(range(k), size)]
            assert distance_to_inlet_words(model, k, x0, s, slot) == 20*k + s
            for target in targets:
                word = sum(bit << i for i, bit in enumerate(target))
                assert loss_at(stars.work, word) == 0 and loss_at(stars.printed, word) == s
            for _ in range(12):
                word = [rng.randrange(2) for _ in range(model.clones)]
                direct = min(sum(a != b for a, b in zip(word, target)) for target in targets)
                assert direct == distance_to_inlet_words(model, k, word, s, slot)
                candidates += len(targets)
    return candidates


if __name__ == "__main__":
    print("Paired neutral and signed work rates", hamming_rates(), flush=True)
    stars = PrintedStars(4)
    print("Literal star words and marked outcomes", stars.literal_controls(), flush=True)
    print("Full colliding configurations and distance comparisons", stars.collisions(), access_checks(stars))
    print("Upper fast loss, upper fast integral, lower slow loss and lower slow integral",
          tuple(round(float(v), 8) for v in certify_window()), flush=True)
    k = 512
    model = SplitRows(frontend(k, oriented_graph(k, Random(1395))))
    for slot in (0, 3):
        initial = inlet_word(model, k, list(range(k)), slot)
        result = observed_renewals(model, MatchedCells(model, k), initial, k, 4, Random(3801))
        print("Q inlet, native steps and minimum loss", slot, result[0], result[1])
