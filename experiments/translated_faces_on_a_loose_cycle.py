"""Uniform mask-register instructions and an exact finite emulator for switched native draws."""

from fractions import Fraction as F

from microscopic_output_from_signed_row_queries import private_fields, signs
from passive_packet_perfect_sample import weighted_index
from signed_row_covers_on_a_loose_clause_cycle import ReferenceCycle, named_word, schedule


def split_word(word, n):
    return tuple(sum((word >> (2*i+j) & 1) << i for i in range(n)) for j in (0, 1))


def interleave(xs, ys, n):
    return sum(((xs >> i & 1) + 2*(ys >> i & 1)) << (2*i) for i in range(n))


def forced_sites(private, twists, decorated):
    fields = [private_fields(z, decorated) for z in private]
    forced = []
    for i, (u, _, w) in enumerate(fields):
        previous = fields[i-1][1]
        e, f = (u, previous) if twists[i] else (u + previous, 0)
        forced.append(int(e != f) + 2*int(w != 0))
    return tuple(forced)


class ProjectedFace:
    """Each prefix count and address instruction is a polynomial-time classical function."""

    def __init__(self, forced, cap):
        self.forced = tuple(forced)
        self.n = len(self.forced)
        if self.n < 3 or not 0 <= cap <= self.n or any(h not in range(4) for h in self.forced):
            raise ValueError("supply a valid cyclic face and a row cap between zero and its length")
        self.cap = cap
        self.support = sum(h << (2*i) for i, h in enumerate(self.forced))

    def histogram(self, width=0, prefix=0, character=0):
        """Signed counts by cyclic cover cost, with low mask bits pinned to a prefix."""
        if not 0 <= width <= 2*self.n or not 0 <= prefix < 1 << width:
            raise ValueError("invalid interleaved mask prefix")
        fixed = (1 << width) - 1
        total = [0]*(self.n+1)
        permitted = []
        for i, forced in enumerate(self.forced):
            known = fixed >> (2*i) & 3
            value = prefix >> (2*i) & 3
            parity = character >> (2*i) & 3
            permitted.append([(m, signs(parity, m)) for m in range(4)
                              if m & forced == m and m & known == value])
        for seam in (0, 1):
            state = {(seam, 0): 1}
            for allowed in permitted:
                after = {}
                for (previous, cost), count in state.items():
                    for mark, sign in allowed:
                        omitted = int(not (mark & 2 or (mark & 1 and previous)))
                        key = omitted, cost+1-omitted
                        after[key] = after.get(key, 0) + sign*count
                state = after
            for (last, cost), count in state.items():
                if last == seam:
                    total[cost] += count
        exception = sum(1 << (2*i) for i in range(self.n))
        if exception & self.support == exception and exception & fixed == prefix:
            total[(self.n+1)//2] += (-1)**(self.n+1) * signs(character, exception)
        return total

    def count(self, width=0, prefix=0):
        return sum(self.histogram(width, prefix)[:self.cap+1])

    def child_counts(self, width, prefix):
        return (self.count(width+1, prefix), self.count(width+1, prefix | (1 << width)))

    @property
    def return_probability(self):
        return F(self.count(), 1 << self.support.bit_count())

    def error_probability(self, word):
        """Probability of a specified output after removing the known and hidden translations."""
        coefficient = sum(self.histogram(character=word)[:self.cap+1])
        return F(coefficient**2, (1 << (2*self.n))*self.count())

    def address(self, mask, slot):
        rows = schedule(self.n, *split_word(mask, self.n))
        return rows[slot] if slot < len(rows) else (0, 0)

    def measure(self, backend, orientation, reference, rng):
        """Backend calls are conditional rotations, a known phase, indexed rows, then Hadamards."""
        backend.start(2*self.n)
        for i in range(2*self.n):
            backend.conditional_rotation(i, self.child_counts)
        backend.known_phase(orientation)
        for slot in range(self.cap):
            backend.indexed_row(lambda mask, j=slot: self.address(mask, j), reference)
        return backend.hadamard_measure(rng)


class LooseFaceSampler:
    """Reference row signs use three little-endian negation bits in the printed slot order."""

    def __init__(self, reference, decorated, cap, *, reweight_private=False):
        self.reference = tuple(reference)
        self.n = len(self.reference)
        if any(bits not in range(8) for bits in self.reference):
            raise ValueError("invalid public reference row")
        if self.n < 3 or not 0 <= cap <= self.n:
            raise ValueError("invalid cycle size or query cap")
        self.twists = tuple((r ^ (self.reference[i-1] >> 1)) & 1
                            for i, r in enumerate(self.reference))
        self.offset = sum(((r & 1) + 2*(r >> 2)) << (2*i) for i, r in enumerate(self.reference))
        self.decorated = decorated
        self.cap = cap
        if reweight_private:
            from reweighting_loose_cycle_private_fields import TypeWeightedReference
            self.source = TypeWeightedReference(decorated, self.twists, cap)
        else:
            self.source = ReferenceCycle(decorated, self.twists)

    def draw(self, backend, rng):
        xs, ys, private = self.source.draw(rng)
        face = ProjectedFace(forced_sites(private, self.twists, self.decorated), self.cap)
        orientation = self.offset ^ interleave(xs, ys, self.n)
        raw = face.measure(backend, orientation, self.reference, rng)
        return named_word(*split_word(raw, self.n), private, rng.randrange(2), self.decorated)


class ExactRowEmulator:
    """Exact state-vector test backend. Only indexed_row receives the hidden signed row data."""

    def __init__(self, signed_rows):
        self._rows = tuple(signed_rows)

    def start(self, nbits):
        self.nbits = nbits
        self.calls = 0
        self.probabilities = {0: F(1)}
        self.phases = {}

    def conditional_rotation(self, i, children):
        following = {}
        for prefix, mass in self.probabilities.items():
            counts = children(i, prefix)
            norm = sum(counts)
            for bit, weight in enumerate(counts):
                if weight:
                    following[prefix | (bit << i)] = mass * F(weight, norm)
        self.probabilities = following

    def known_phase(self, orientation):
        if len(set(self.probabilities.values())) != 1:
            raise ArithmeticError("the conditional rotations did not produce equal mask magnitudes")
        self.phases = {m: signs(m, orientation) for m in self.probabilities}

    def indexed_row(self, address, reference):
        self.calls += 1
        for m in self.phases:
            row, character = address(m)
            self.phases[m] *= signs(character, self._rows[row] ^ reference[row])

    def hadamard_measure(self, rng):
        active = 0
        for mask in self.phases:
            active |= mask
        sites = [i for i in range(self.nbits) if active >> i & 1]
        amplitudes = [0]*(1 << len(sites))
        for mask, phase in self.phases.items():
            rank = sum((mask >> i & 1) << j for j, i in enumerate(sites))
            amplitudes[rank] = phase
        for j in range(len(sites)):
            half = 1 << j
            for start in range(0, len(amplitudes), 2*half):
                for i in range(start, start+half):
                    a, b = amplitudes[i], amplitudes[i+half]
                    amplitudes[i], amplitudes[i+half] = a+b, a-b
        self.amplitudes = amplitudes
        chosen = weighted_index([a*a for a in amplitudes], rng)
        raw = rng.getrandbits(self.nbits) & ~active
        return raw | sum((chosen >> j & 1) << i for j, i in enumerate(sites))
