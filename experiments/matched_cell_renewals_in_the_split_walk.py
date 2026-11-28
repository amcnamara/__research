"""Native matched-cell resets, crossing births and a finite certificate for their clocks."""

from collections import Counter
from fractions import Fraction
from math import factorial


class MatchedCells:
    def __init__(self, model, k):
        old = {v: name for name, fiber in model.fibers.items() for v in fiber}
        self.core = tuple(old[v+1] <= 4*k for v in range(model.clones))
        owner = {i: i for i in range(k)}
        for j in range(12*k, 14*k, 2):
            tail, head, _ = model.effective[j]
            q, p = (old[-tail]-1)//2, (old[head]-1)//2
            if not k <= q < 2*k or not 0 <= p < k or q in owner:
                raise ValueError("the third printed lane must be a Q-to-P matching")
            owner[q] = p
        if len(set(owner[i] for i in range(k, 2*k))) != k:
            raise ValueError("the selected lane is not a matching")
        self.cell = tuple(owner[(old[v]-1)//2] if old[v] <= 4*k else (old[v]-4*k-1)//3
                          for v in range(1, model.clones+1))
        self.internal = [[] for _ in range(k)]
        self.positive = [0]*k
        for j, row in enumerate(model.effective):
            for v in row:
                if v > 0:
                    self.positive[self.cell[v-1]] += 1
            if j < 8*k or j >= 16*k or 12*k <= j < 14*k:
                sites = {self.cell[abs(v)-1] for v in row}
                if len(sites) != 1 or all(v > 0 for v in row):
                    raise ValueError("an internal row needs a local negative choice")
                self.internal[sites.pop()].append(j)
        if (set(Counter(self.cell).values()) != {48} or set(self.positive) != {75}
                or any(len(rows) != 58 for rows in self.internal)):
            raise ValueError("unexpected printed matched-cell counts")

    @staticmethod
    def reset_floor():
        # e^(152/3) < (11/4)^51 < 2^75.
        return Fraction(2, 3)**48 / (2**75 * factorial(48))


def observed_renewals(model, cells, initial, k, duration, rng):
    """Unmodified native clocks, retaining only full-cell extinction and reactivation counts."""
    bits = list(initial[:model.clones])
    rows = model.effective
    at = [[] for _ in bits]
    true = []
    failed, slots = [], {}
    for j, row in enumerate(rows):
        total = 0
        for v in row:
            total += bits[abs(v)-1] ^ (v < 0)
            at[abs(v)-1].append((j, 1 if v > 0 else -1))
        true.append(total)
        if total == 0:
            slots[j] = len(failed)
            failed.append(j)
    occupied = [0]*k
    for i, bit in enumerate(bits):
        if bit and cells.core[i]:
            occupied[cells.cell[i]] += 1
    initial_active = sum(v > 0 for v in occupied)
    visits, births, deaths = 0, 0, 0
    feedback = Counter()
    min_loss, minimum_active = len(failed), initial_active
    time = 0.
    while failed:
        time += rng.expovariate(len(failed))
        if time > duration:
            break
        visits += 1
        j = rng.choice(failed)
        row = rows[j]
        choice = rng.randrange(3)
        if choice >= len(row):
            continue
        i = abs(row[choice])-1
        sign = 1-2*bits[i]
        bits[i] ^= 1
        if 8*k <= j < 16*k and choice:
            feedback["P to Q" if j < 12*k else "Q to P"] += 1
        if j < 8*k and j % 8 < 2 and choice == 0:
            feedback["pin deletion"] += 1
        if cells.core[i]:
            h = cells.cell[i]
            if occupied[h] == 0:
                assert sign == 1 and len(row) == 3 and row[choice] > 0
                assert 8*k <= j < 16*k and cells.cell[-row[0]-1] != h
                births += 1
            occupied[h] += sign
            if occupied[h] == 0:
                deaths += 1
                minimum_active = min(minimum_active, initial_active+births-deaths)
        for t, signed in at[i]:
            before = true[t]
            true[t] += sign*signed
            if true[t] == 0:
                slots[t] = len(failed)
                failed.append(t)
            elif before == 0:
                pos = slots.pop(t)
                last = failed.pop()
                if pos < len(failed):
                    failed[pos] = last
                    slots[last] = pos
        min_loss = min(min_loss, len(failed))
    assert sum(v > 0 for v in occupied) == initial_active+births-deaths
    return (visits, min_loss, minimum_active, births, deaths,
            feedback["P to Q"], feedback["Q to P"], feedback["pin deletion"])
