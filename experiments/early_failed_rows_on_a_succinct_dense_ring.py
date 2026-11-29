"""Index distinct signed cells and an optimum that never evaluates the hidden circuit."""

from math import comb
from fractions import Fraction

from succinct_signed_packets_for_circuit_acceptance import PacketRing


class EarlyRing(PacketRing):
    def __init__(self, bits, accept, copies=1):
        if bits < 0 or copies < 1:
            raise ValueError("Expected a nonnegative input length and a positive copy count")
        self.bits = bits
        self.accept = accept
        self.seeds = 1 << bits
        self.copies = copies
        self.cells = (4*self.seeds+1)*copies
        self.sites = 2*self.cells
        self.rows = 8*self.cells

    def active(self, cell):
        group = cell // self.copies
        return group >= self.seeds or bool(self.accept(group))

    def source_row(self, index):
        if not 0 <= index < self.rows:
            raise IndexError("Source row out of range")
        cell, slot = divmod(index, 8)
        successor = (cell+1) % self.cells
        u, v = 2*cell+1, 2*cell+2
        next_u, next_v = 2*successor+1, 2*successor+2
        if slot == 0 and not self.active(cell):
            return -next_v, v, next_u
        return tuple(-site if slot >> port & 1 else site for port, site in enumerate((u, v, next_u)))

    def optimal_bit(self, address, decorated, anchor=0):
        root = self.sites+1
        private = 13 if decorated else 10
        if not 1 <= address <= root+private*self.rows:
            raise IndexError("Native bit out of range")
        if address < root:
            return 0
        if address == root:
            return anchor
        row, position = divmod(address-root-1, private)
        if position == private-1:
            return 0
        port, offset = divmod(position, 3+int(decorated))
        slot = row % 8
        jump = (slot & -slot).bit_length()-1 if slot else 0
        if offset == 0:
            return anchor ^ int(port >= jump)
        if offset == 3:
            return 1 ^ anchor ^ int(port > jump)
        return 1


def failed_label(cell, mode, anchor=0):
    width = {"raw": 1, "bare": 19, "decorated": 25}[mode]
    return 8*cell*width + (anchor if mode != "raw" else 0)


def sound_rank_value(seeds, rank, queries):
    if not 1 <= rank <= seeds or not 0 <= queries <= seeds:
        raise ValueError("Rank and budget must lie in the early address range")
    return 1 - Fraction(comb(seeds-rank, queries), comb(seeds, queries))


def sampled_minimum(predicate, length, rank, rng):
    """Classical simulation of a pairwise-independent sample list with cheap random access."""
    if not 1 <= rank <= length:
        raise ValueError("The target rank must lie in the address range")
    address_bits = (length-1).bit_length()
    universe = 1 << address_bits
    target = (8*universe+rank-1)//rank
    size = 1 << (target-1).bit_length()
    mask = [rng.randrange(universe) for _ in range((size-1).bit_length())]
    shift = rng.randrange(universe)
    best = None
    for j in range(size):
        address = shift
        for bit, column in enumerate(mask):
            if j >> bit & 1:
                address ^= column
        if address < length and predicate(address) and (best is None or address < best):
            best = address
    return best
