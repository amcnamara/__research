"""Bell bit syndromes, signed phase sampling, and bounded corrections on cubic exact-one inputs."""

from fractions import Fraction
from math import comb

from optimal_bell_link_normalization_for_cubic_sat import occurrence_lists


def parity(x):
    return x.bit_count() & 1


def binary_kernel(rows,width):
    """Produce kernel rows whose restriction to the free columns is the identity."""
    equations = list(rows)
    pivots = []
    for j in range(width):
        r = len(pivots)
        pick = next((i for i in range(r,len(equations)) if equations[i] >> j & 1),None)
        if pick is None:
            continue
        equations[r],equations[pick] = equations[pick],equations[r]
        for i in range(len(equations)):
            if i != r and equations[i] >> j & 1:
                equations[i] ^= equations[r]
        pivots.append(j)
    free = tuple(j for j in range(width) if j not in pivots)
    basis = tuple((1<<j) | sum(((row >> j) & 1)<<i for i,row in zip(pivots,equations))
                  for j in free)
    return free,basis


def walsh(values):
    table = list(values)
    width = 1
    while width < len(table):
        for start in range(0,len(table),2*width):
            for i in range(start,start+width):
                a,b = table[i],table[i+width]
                table[i],table[i+width] = a+b,a-b
        width *= 2
    return table


class CubicBellLinks:
    def __init__(self,rows):
        self.rows = tuple(map(tuple,rows))
        groups = occurrence_lists(self.rows)
        self.m = len(groups)
        if self.m == 0:
            raise ValueError("the source needs at least one clause")
        ids = {(v,j):3*j+i for j,row in enumerate(self.rows) for i,v in enumerate(row)}
        self.stars = tuple(sum(1<<ids[e] for e in group) for group in groups)
        self.free,self.basis = binary_kernel([sum(1<<v for v in row) for row in self.rows],self.m)

    def repeated(self,x):
        return sum(star for v,star in enumerate(self.stars) if x >> v & 1)

    def source_phase(self,z):
        return sum(parity(z & star)<<v for v,star in enumerate(self.stars))

    def singleton(self,y):
        return 0 <= y < 1<<(3*self.m) and all(((y>>(3*j)) & 7) in (1,2,4) for j in range(self.m))

    def unrepeat(self,y):
        if not 0 <= y < 1<<(3*self.m):
            raise ValueError("wire word outside source")
        x = sum((y & g == g)<<v for v,g in enumerate(self.stars))
        return x if self.repeated(x) == y else None

    def decode(self,s,tag):
        """Use a retained variable word and the measured bit flips to recover a verified old word."""
        if not 0 <= tag < 1<<self.m:
            raise ValueError("variable record outside source")
        y = s ^ self.repeated(tag)
        return self.unrepeat(y) if self.singleton(y) else None

    def differences(self):
        out = [0]
        for d in self.basis:
            out.extend(x ^ d for x in tuple(out))
        return out

    def phase_spectrum(self,s,tag):
        if not self.singleton(s ^ self.repeated(tag)):
            raise ValueError("tag must satisfy the received switched constraints")
        feasible = [int(self.singleton(s ^ self.repeated(tag ^ d))) for d in self.differences()]
        return walsh(feasible)

    def uniform_sample(self,rng):
        """Exact joint Bell law, coupled classically to one compatible switched assignment."""
        tag = rng.getrandbits(self.m)
        y = sum(1<<(3*j+rng.randrange(3)) for j in range(self.m))
        s = self.repeated(tag) ^ y
        coeffs = self.phase_spectrum(s,tag)
        target = rng.randrange(sum(a*a for a in coeffs))
        for label,a in enumerate(coeffs):
            target -= a*a
            if target < 0:
                break
        t = rng.getrandbits(self.m)
        for i,(f,b) in enumerate(zip(self.free,self.basis,strict=True)):
            t ^= (parity(t & b) ^ ((label >> i) & 1)) << f
        z = rng.getrandbits(3*self.m)
        discrepancy = self.source_phase(z) ^ t
        for v,star in enumerate(self.stars):
            if discrepancy >> v & 1:
                z ^= star & -star
        return s,z,tag


def diagonal_prism_success(m,kappa):
    kappa = Fraction(kappa)
    if m < 6 or m%6 or kappa < 1:
        raise ValueError("expected a six-periodic prism and a condition number at least one")
    u = kappa**4
    return (u**m+2)/(u+2)**m


def fair_edit_count(m,clause_budget):
    """Count trit strings within the budget of any of the three constant labels."""
    if m < 1 or clause_budget < 0:
        raise ValueError("invalid length or budget")
    return sum(comb(m,i)*comb(m-i,j) for i in range(m+1) for j in range(m-i+1)
               if m-max(i,j,m-i-j) <= clause_budget)


def optimal_prism_repair(source,solutions,syndrome,tag):
    """Return the nearest verified prism assignment, changed clauses, and changed occurrence bits."""
    y = source.repeated(tag) ^ syndrome
    if not source.singleton(y) or not solutions:
        raise ValueError("a singleton word and a nonempty solution list are required")
    candidates = []
    for word in solutions:
        goal = source.repeated(word)
        if not source.singleton(goal):
            raise ValueError("a supplied phase fails the original formula")
        difference = y ^ goal
        edits = tuple(j for j in range(source.m) if difference >> (3*j) & 7)
        candidates.append((len(edits),word,edits,difference))
    _,word,edits,difference = min(candidates)
    return word,edits,difference
