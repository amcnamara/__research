"""Canonical XOR wires and polynomial Fourier moment tests for a fixed relaxation degree."""

from degree_four_xor_rectangle_circuits import GramProof, singleton


def cut_between_bits(mask):
    """Return the mask left of the first balanced-tree split separating two occupied sites."""
    first = (mask & -mask).bit_length()-1
    last = mask.bit_length()-1
    level = (first ^ last).bit_length()-1
    if level < 0:
        raise ValueError("at least two different bits are needed for a split")
    midpoint = (last >> level) << level
    return (1 << midpoint)-1


class CharacterCircuit:
    """Compute each character along the same balanced tree on the original site ordering."""

    def __init__(self, sites, masks):
        if sites < 0:
            raise ValueError("expected a nonnegative source size")
        self.sites = sites
        self.gates = []
        self.wires = {0: 0, **{1 << j: j+1 for j in range(sites)}}
        for mask in sorted(set(masks)):
            if not 0 <= mask < 1 << sites:
                raise ValueError("character lies outside the source")
            self._build(mask)

    def _build(self, mask):
        if mask not in self.wires:
            left = mask & cut_between_bits(mask)
            a, b = self._build(left), self._build(mask ^ left)
            self.gates.append((a, b))
            self.wires[mask] = self.sites+len(self.gates)
        return self.wires[mask]


class CharacterProof:
    """Check each product identity by the degree-four Gram rules on the actual named gates."""

    def __init__(self, circuit):
        self.circuit = circuit
        self.gram = GramProof(circuit)
        self.done = {}

    def product(self, a, b):
        """Return a bound in units of one gate's Gram error. A zero denotes an identity."""
        key = tuple(sorted((a, b)))
        if key in self.done:
            return self.done[key]
        c = a ^ b
        W = self.circuit.wires
        wa, wb, wc = map(singleton, (W[a], W[b], W[c]))
        budget = 0
        if a and b and a != b:
            cut = cut_between_bits(a | b)
            al, bl = a & cut, b & cut
            ar, br = a ^ al, b ^ bl
            left_cost, right_cost = self.product(al, bl), self.product(ar, br)
            quad = [singleton(W[x]) for x in (al, ar, bl, br)]
            columns = [singleton(W[x]) for x in (al ^ bl, ar ^ br)]
            self.gram.interchange(quad, (wa, wb), columns)
            budget = left_cost+right_cost+sum(bool(l and r) for l, r in
                                               ((al, ar), (bl, br), (al ^ bl, ar ^ br)))
        assert self.gram.equal(wa ^ wb, wc)
        self.done[key] = budget
        return budget


def sumsets(dictionary, degree):
    letters = frozenset(dictionary)
    if 0 not in letters or degree < 1 or any(a < 0 for a in letters):
        raise ValueError("expected nonnegative character masks, the identity, and positive order")
    levels = [frozenset({0})]
    for _ in range(degree):
        levels.append(frozenset(a ^ b for a in levels[-1] for b in letters))
    return levels


def failure_terms(row):
    if len(row) != 3 or 0 in row or len({abs(v) for v in row}) != 3:
        raise ValueError("expected a proper signed ternary clause")
    terms = [(0, 1)]
    for v in row:
        mask, sign = 1 << (abs(v)-1), 1 if v > 0 else -1
        terms += [(u ^ mask, c*sign) for u, c in terms]
    return terms


def localized_numerator(moment, row, shift=0):
    """Eight times the failed-clause expectation after multiplication by a character."""
    return sum(sign*moment[shift ^ mask] for mask, sign in failure_terms(row))


def fwht(values):
    """Unnormalized Walsh transform in natural binary order."""
    out = list(values)
    n = len(out)
    if n < 1 or n & (n-1):
        raise ValueError("the transform requires a positive power of two")
    half = 1
    while half < n:
        for lo in range(0, n, 2*half):
            for j in range(lo, lo+half):
                a, b = out[j], out[j+half]
                out[j], out[j+half] = a+b, a-b
        half *= 2
    return out
