"""Evaluate the sign of every thermal fiber when the row dependencies are disjoint."""

from functools import cache
from math import comb

from synthesizing_pauli_clause_updates import parity


def reduce_row(row, basis):
    support = 0
    while row:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            break
        other, accepted = basis[pivot]
        row ^= other
        support ^= accepted
    return row, support


@cache
def majority_spectrum(n):
    """Integer Walsh numerators and total squared mass by error size."""
    if n < 1 or not n % 2:
        raise ValueError("majority uses a positive odd number of rows")
    result = []
    for size in range(n+1):
        coefficient = sum((-1)**a * comb(size,a) * comb(n-size,b)
                          * (1 if 2*(a+b) < n else -1)
                          for a in range(size+1) for b in range(n-size+1))
        result.append((coefficient,comb(n,size)*coefficient**2))
    if sum(mass for _,mass in result) != 1 << (2*n):
        raise ArithmeticError("the majority phase has incorrect total spectral mass")
    return result


def unrank_subset(indices, count, rank):
    subset = 0
    for i, index in enumerate(indices):
        if not count:
            break
        others = comb(len(indices)-i-1,count)
        if rank >= others:
            rank -= others
            subset |= 1 << index
            count -= 1
    if count or rank:
        raise ValueError("subset rank outside its weight layer")
    return subset


class DisjointThermalPhase:
    """Read a syndrome phase and draw its exact squared Fourier law from signed rows."""

    def __init__(self, rows):
        self.rows = tuple(rows)
        self.basis = {}
        self.dependencies = []
        used = 0
        for i,row in enumerate(self.rows):
            if row < 0:
                raise ValueError("binary row masks must be nonnegative")
            residual, support = reduce_row(row,self.basis)
            support ^= 1 << i
            if residual:
                self.basis[residual.bit_length()-1] = residual,support
            else:
                if support & used:
                    raise ValueError("the fundamental row circuits overlap")
                used |= support
                self.dependencies.append(support)
        self.odd = [d for d in self.dependencies if parity(d)]

    def phase(self, syndrome):
        if syndrome < 0:
            raise ValueError("a syndrome is a nonnegative binary mask")
        residual, representative = reduce_row(syndrome,self.basis)
        if residual:
            raise ValueError("the address is outside the syndrome image")
        bit = parity(representative)
        for block in self.odd:
            bit ^= 2*(representative & block).bit_count() > block.bit_count()
        return (-1)**bit

    def sample_word(self, rng):
        word = (1 << len(self.rows))-1
        for block in self.odd:
            indices = [i for i in range(len(self.rows)) if (block >> i)&1]
            n = len(indices)
            choice = rng.getrandbits(2*n)
            for size,(coefficient,mass) in enumerate(majority_spectrum(n)):
                if choice < mass:
                    word ^= unrank_subset(indices,size,choice//coefficient**2)
                    break
                choice -= mass
        if any(parity(word & d) for d in self.dependencies):
            raise ArithmeticError("Fourier sampling returned an unattainable profile")
        return word



class RepeatedCircuitPhase:
    """Collapse identical augmented rows and recognize unchanged majority phases."""

    def __init__(self, rows):
        positions = {}
        for i,row in enumerate(rows):
            positions.setdefault(row,[]).append(i)
        self.groups = list(positions.values())
        self.phase_on_types = DisjointThermalPhase(positions)
        for d in self.phase_on_types.odd:
            counts = sorted(len(group) for i,group in enumerate(self.groups) if d & (1 << i))
            if counts[0] != counts[-1] and not (len(counts) == 3 and counts[0] == counts[1]):
                raise ValueError("the repeated odd circuit needs a verified majority rule")

    def phase(self, syndrome):
        return self.phase_on_types.phase(syndrome)

    def sample_word(self, rng):
        types = self.phase_on_types.sample_word(rng)
        return sum(1 << p for i,group in enumerate(self.groups) if types & (1 << i) for p in group)
