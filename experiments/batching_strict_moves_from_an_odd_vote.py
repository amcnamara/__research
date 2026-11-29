"""Verify and find nine batches of strictly legal single-site corrections toward a named word."""

from bisect import bisect_right
from random import SystemRandom


BOUNDARIES = (0, 28, 56, 86, 120, 161, 215, 297, 454, 1000)


class StrictBatches:
    def __init__(self, repair, start, target):
        if not (0 <= start < 1 << len(repair.names) and 0 <= target < 1 << len(repair.names)):
            raise ValueError("the start and destination must use the received site names")
        self.repair = repair
        self.start = start
        self.target = target
        self.moving = tuple(i for i in range(len(repair.names)) if (start ^ target) >> i & 1)
        self.neighbors = {i: {i} for i in self.moving}
        for row in repair.rows:
            active = [abs(v)-1 for v in row if abs(v)-1 in self.neighbors]
            for i in active:
                self.neighbors[i].update(active)

    def inspect(self, colors):
        """Count rows definitely failed at each site's turn in every within-batch order."""
        if colors.keys() != self.neighbors.keys() or any(
                not 0 <= b < len(BOUNDARIES)-1 for b in colors.values()):
            raise ValueError("provide exactly one valid batch for each changed site")
        word = self.start
        failed = self.repair.syndrome(word)
        counts = {}
        for batch in range(len(BOUNDARIES)-1):
            occupied = shared = parity = 0
            group = [i for i in self.moving if colors[i] == batch]
            for i in group:
                hits = self.repair.incidences[i]
                shared |= occupied & hits
                occupied |= hits
                parity ^= hits
                word ^= 1 << i
            available = failed & ~shared
            for i in group:
                counts[i] = (self.repair.incidences[i] & available).bit_count()
            failed ^= parity
        assert word == self.target and failed == self.repair.syndrome(word)
        return counts

    def find(self, rng=None, max_resamples=None):
        """Resample a failed site's own and neighboring independent colors."""
        rng = SystemRandom() if rng is None else rng

        def color():
            return bisect_right(BOUNDARIES, rng.randrange(1000)) - 1

        colors = {i: color() for i in self.moving}
        steps = 0
        while True:
            counts = self.inspect(colors)
            bad = next((i for i in self.moving if 2*counts[i] <= self.repair.degree), None)
            if bad is None:
                return colors, steps
            if max_resamples is not None and steps >= max_resamples:
                return None, steps
            for i in sorted(self.neighbors[bad]):
                colors[i] = color()
            steps += 1

    def follow(self, colors, rng=None):
        """Yield actual signed word and parity cost after every individual strict flip."""
        rng = SystemRandom() if rng is None else rng
        if any(2*n <= self.repair.degree for n in self.inspect(colors).values()):
            raise ValueError("the supplied batch certificate has an unsafe site")
        word = self.start
        failed = self.repair.syndrome(word)
        yield word, failed.bit_count()
        for b in range(len(BOUNDARIES)-1):
            group = [i for i in self.moving if colors[i] == b]
            rng.shuffle(group)
            for i in group:
                after = failed ^ self.repair.incidences[i]
                assert after.bit_count() < failed.bit_count()
                word ^= 1 << i
                failed = after
                yield word, failed.bit_count()
        assert word == self.target
