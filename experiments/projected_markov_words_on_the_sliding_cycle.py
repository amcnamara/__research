"""Exact scores and draws after projecting a cyclic binary order-two Markov amplitude."""

from collections import defaultdict
from fractions import Fraction
from math import lcm


class ProjectedMarkovCycle:
    def __init__(self, n, degree, amplitudes):
        if n < 3 or not 0 <= degree <= n:
            raise ValueError("invalid cycle length or hard degree")
        entries = [Fraction(x) for row in amplitudes for x in row]
        if len(amplitudes) != 4 or any(len(row) != 2 for row in amplitudes) or min(entries) <= 0:
            raise ValueError("supply a positive amplitude for each binary transition")
        self.n = n
        self.degree = degree
        common = lcm(*(a.denominator for a in entries))
        self.steps = [[(((s & 1) << 1) | c,c,int(common*entries[2*s+c]))
                       for c in range(2)] for s in range(4)]
        self.joint = [[(4*v+w,c,e,a*b) for v,c,a in self.steps[s]
                       for w,e,b in self.steps[t]] for s in range(4) for t in range(4)]
        self.norm = self.prefix_mass(0,0)

    def amplitude(self, word):
        """Integer common multiple of the projected amplitude on a complete raw word."""
        if word < 0 or word.bit_length() > self.n:
            raise ValueError("word outside the cycle")
        total = 0
        for start in range(4):
            table = {(start,0): 1}
            for i in range(self.n):
                bit = (word >> i) & 1
                following = defaultdict(int)
                for (s,j),weight in table.items():
                    for v,c,a in self.steps[s]:
                        value = weight*a
                        following[v,j] += value
                        if j < self.degree:
                            following[v,j+1] += value if bit == c else -value
                table = following
            total += sum(weight for (s,_),weight in table.items() if s == start)
        return total

    def prefix_mass(self, word, length):
        """Sum of squared integer amplitudes over all completions of the low prefix bits."""
        if not 0 <= length <= self.n or word < 0 or word.bit_length() > length:
            raise ValueError("invalid prefix")
        total = 0
        for start in range(16):
            table = {(start,0,0): 1}
            for i in range(self.n):
                pinned = i < length
                bit = (word >> i) & 1
                following = defaultdict(int)
                for (s,j,k),weight in table.items():
                    for v,c,e,a in self.joint[s]:
                        value = weight*a if pinned else 2*weight*a
                        following[v,j,k] += value
                        if j < self.degree and k < self.degree:
                            following[v,j+1,k+1] += value if c == e else -value
                        if pinned and j < self.degree:
                            following[v,j+1,k] += value if bit == c else -value
                        if pinned and k < self.degree:
                            following[v,j,k+1] += value if bit == e else -value
                table = following
            total += sum(weight for (s,_,_),weight in table.items() if s == start)
        return total

    def atom(self, word):
        return Fraction(self.amplitude(word)**2,self.norm)

    def draw(self, rng):
        word,total = 0,self.norm
        for i in range(self.n):
            zero = self.prefix_mass(word,i+1)
            if rng.randrange(total) < zero:
                total = zero
            else:
                word |= 1 << i
                total -= zero
        return word
