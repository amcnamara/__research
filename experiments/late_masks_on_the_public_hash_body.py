"""A public family with the two parts of its request read separately."""
from passive_histories_on_a_public_noise_verifier import (
    affine_response, original_affine, parity, read_source,
)


class TripleBook:
    """The empty-source layout and an activated coefficient suffix are public.
    Only the sender reads the hash prefix. Neither party receives a solution.
    """
    def __init__(self, template, suffix):
        self.p = p = template
        self.suffix = suffix
        rows = read_source(p, (None,)*p.mark + suffix)
        basis = original_affine(p.names, rows)
        if sum(row for row, b in basis) != (2 << p.names)-2 or 3*len(basis) != p.names:
            raise ValueError
        self.fixed = {}
        used = 0
        for row, b in basis:
            row >>= 1
            if used & row:
                raise ValueError
            used |= row
            pivot = row.bit_length()-1
            self.fixed[pivot] = row, b
        self.free = tuple(i for i in range(p.names) if i not in self.fixed)
        self.size = 1 << len(self.free)

    def word(self, j):
        if not 0 <= j < self.size:
            raise ValueError
        x = sum(((j >> i) & 1) << bit for i, bit in enumerate(self.free))
        for bit, (row, b) in self.fixed.items():
            x |= (parity(row & x) ^ b) << bit
        return x

    def index(self, sigma):
        """Dummy zero mask. No dependence on a later question."""
        p = self.p
        assert len(sigma) == p.start
        hist = tuple(sigma)+(0,)*(p.D+1)
        trials = [tuple((i, a+1, a+1) for i, a in enumerate(hist+(b,))) + self.suffix
                  for b in (0, 1)]
        out = affine_response(p, trials)
        if out is None:
            return None
        x = out[0]
        j = sum(((x >> bit) & 1) << i for i, bit in enumerate(self.free))
        assert self.word(j) == x
        return j

    def reply(self, j, h, z):
        return parity(h & self.p.field.tag(self.word(j), self.p.t)) ^ z

    def message(self, j, budget, signs):
        """Send a bin and one shared sign. Dead can use any valid message."""
        if budget < 1 or len(signs) != self.size:
            raise ValueError
        if j is None:
            return 0
        width = max(self.size >> (budget-1), 1)
        return 2*(j//width)+signs[j]

    def majority(self, msg, budget, signs, h, z):
        width = max(self.size >> (budget-1), 1)
        start = (msg >> 1)*width
        vote = sum((-1)**(signs[i] ^ self.reply(i, h, z))
                   for i in range(start, start+width))
        # A fixed tie sign is fine with iid public signs.
        return (msg & 1) ^ int(vote < 0)
