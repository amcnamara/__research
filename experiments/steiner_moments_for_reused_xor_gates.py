"""Positive three-site laws and degree-three moments under reusable binary XOR gates."""

from itertools import combinations


class SteinerMoments:
    """A signed partial Steiner triple system. Point zero is the identity."""

    def __init__(self, sites, signed_triples):
        self.labels = [(1, p) for p in range(sites + 1)]
        self.last_point = sites
        self.third = {}
        for row, phase in signed_triples:
            if len(row) != 3 or any(not 1 <= v <= sites for v in row):
                raise ValueError("expected three original site names")
            self._triple(*row, phase)

    def _triple(self, a, b, c, phase):
        if phase not in (-1, 1) or len({a, b, c}) != 3 or min(a, b, c) < 1:
            raise ValueError("expected a signed triple of distinct nonidentity points")
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            key = tuple(sorted((x, y)))
            if key in self.third:
                raise ValueError("two triples have a pair in common")
            self.third[key] = phase, z

    def add_gate(self, left, right, phase=1):
        """Name a new spin equal to phase times the two inputs' product."""
        if phase not in (-1, 1) or not all(0 <= v < len(self.labels) for v in (left, right)):
            raise ValueError("expected earlier wire names and a sign")
        s, a = self.labels[left]
        t, b = self.labels[right]
        if 0 in (a, b):
            sign, point = 1, a or b
        elif a == b:
            sign, point = 1, 0
        else:
            key = tuple(sorted((a, b)))
            if key not in self.third:
                self.last_point += 1
                self._triple(a, b, self.last_point, 1)
            sign, point = self.third[key]
        self.labels.append((phase*s*t*sign, point))
        return len(self.labels)-1

    def moment(self, *wires):
        if len(wires) > 3:
            raise ValueError("the functional is defined through total degree three")
        phase = 1
        odd = set()
        for wire in wires:
            sign, point = self.labels[wire]
            phase *= sign
            if point:
                odd.symmetric_difference_update((point,))
        if not odd:
            return phase
        if len(odd) == 3:
            a, b, c = sorted(odd)
            sign, point = self.third.get((a, b), (0, 0))
            if point == c:
                return phase*sign
        return 0

    def atom_numerator(self, wires, spins):
        """Probability of this atom times 2 to the number of tested wires."""
        if len(wires) != len(spins) or len(wires) > 3 or any(s not in (-1, 1) for s in spins):
            raise ValueError("expected at most three signed outcomes")
        total = 0
        for k in range(len(wires)+1):
            for subset in combinations(range(len(wires)), k):
                sign = (-1)**sum(spins[i] < 0 for i in subset)
                total += sign*self.moment(*(wires[i] for i in subset))
        return total
