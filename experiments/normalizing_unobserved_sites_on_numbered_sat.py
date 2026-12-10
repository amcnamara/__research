"""Minimize native clause loss after setting unobserved unipolar exterior sites favorably."""

from collections import Counter

from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords


class NormalizedMeasuredPrint:
    """The input consists of original signed clauses, physical pins and named XOR measurements."""

    def __init__(self, printed, pins, observations, *, repeats=1):
        if not isinstance(repeats, int) or repeats < 1:
            raise ValueError("expected a positive repetition count")
        self.native = native = LastCellNativeWords(printed)
        self.names = tuple(native.mapping[v] for v in native.sites)
        sites = {abs(v) for v in self.names}
        rows = [(Counter(names), rhs) for names, rhs in observations]
        mentioned = {v for counts, _ in rows for v in counts}
        if (not (set(pins) | mentioned) <= sites or any(b not in (0, 1) for b in pins.values())
                or any(rhs not in (0, 1) for _, rhs in rows)):
            raise ValueError("pins and measurements must use received exterior bits")
        rows = [(tuple(v for v, count in names.items() if count % 2), rhs) for names, rhs in rows]
        measured = {v for group, _ in rows for v in group}
        positive = set()
        negative = set()
        for clause in native.printed:
            for literal in clause:
                if abs(literal) in sites:
                    (positive if literal > 0 else negative).add(abs(literal))
        self.base = {v: int(v in positive and v not in negative) for v in sites}
        self.base.update(pins)
        self.variables = tuple(sorted((measured | (positive & negative)) - pins.keys()))
        positions = {v: j for j, v in enumerate(self.variables)}

        # Solve for deviations from the favorable physical bits, substituting named pins.
        self.echelon = {}
        for names, rhs in rows:
            mask = 0
            for v in names:
                rhs ^= self.base[v]
                if v in positions:
                    mask ^= 1 << positions[v]
            while mask:
                top = mask.bit_length() - 1
                if top not in self.echelon:
                    self.echelon[top] = mask, rhs
                    break
                pivot, bit = self.echelon[top]
                mask ^= pivot
                rhs ^= bit
            if not mask and rhs:
                raise ValueError("inconsistent measured exterior")
        self.free = tuple(j for j in range(len(self.variables)) if j not in self.echelon)
        self.pivot_order = sorted(self.echelon)

        pivot_index = {v: i for i, v in enumerate(native.checks.pivots)}
        self.banks = [[] for _ in pivot_index]
        self.multiplicities = [1] * len(self.banks)
        for row in native.source:
            pivot, = (v for v in row if abs(v) in pivot_index)
            p = pivot_index[abs(pivot)]
            other = tuple(native.mapping[abs(v)] * (1 if v > 0 else -1)
                          for v in row if v != pivot)
            if any(abs(v) not in pins for v in other):
                self.multiplicities[p] = repeats
            self.banks[p].append((int((pivot < 0) ^ (native.mapping[abs(pivot)] < 0)), *other))

    def exterior(self, index):
        if index < 0 or index >= 1 << len(self.free):
            raise ValueError("free-coordinate index outside the measured subspace")
        flips = sum(((index >> i) & 1) << j for i, j in enumerate(self.free))
        for j in self.pivot_order:
            row, rhs = self.echelon[j]
            flips |= (rhs ^ ((row & flips).bit_count() & 1)) << j
        word = self.base.copy()
        for j, v in enumerate(self.variables):
            word[v] ^= (flips >> j) & 1
        return word

    def price(self, word):
        total = 0
        for multiplicity, bank in zip(self.multiplicities, self.banks, strict=True):
            losses = [0, 0]
            for false_pivot, a, b in bank:
                if word[abs(a)] == int(a < 0) and word[abs(b)] == int(b < 0):
                    losses[false_pivot] += 1
            total += multiplicity * min(losses)
        return total

    def complete(self, word):
        canonical = sum((1 ^ word[abs(v)] ^ int(v < 0)) << j for j, v in enumerate(self.names))
        _, named = self.native.complete(canonical)
        if any(named[v] != b for v, b in word.items()):
            raise ArithmeticError("the complete word changed a received exterior bit")
        return named

    def passing_word(self):
        """Try the basic solution first; enumerate the reduced nullspace only as needed."""
        pivots = sum(self.multiplicities)
        for index in range(1 << len(self.free)):
            exterior = self.exterior(index)
            if 16 * self.price(exterior) < 45 * pivots:
                return self.complete(exterior)
        return None
