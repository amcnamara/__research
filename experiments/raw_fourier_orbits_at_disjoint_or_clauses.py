"""Exact finite mean and passing tests for every labeled raw-bit polynomial."""

from collections import Counter, deque
from fractions import Fraction
from math import comb, factorial, prod

from source_ground_certificates import is_psd


def reference_profiles(n, degree):
    for threes in range(min(n,degree//3)+1):
        for twos in range(min(n-threes,(degree-3*threes)//2)+1):
            for ones in range(min(n-threes-twos,degree-3*threes-2*twos)+1):
                yield (n-ones-twos-threes,ones,twos,threes)


class MaskOrbits:
    """Orbits under permutations preserving a reference set of raw Fourier bits."""

    def __init__(self, profile, degree):
        self.degree = degree
        self.labels = [(j,s,t) for j,nj in enumerate(profile) if nj
                       for s in range(j+1) for t in range(4-j)]
        self.sizes = [comb(j,s)*comb(3-j,t) for j,s,t in self.labels]
        self.cost = [s+t for j,s,t in self.labels]
        self.choices = [[k for k,(l,_,_) in enumerate(self.labels) if l == j]
                        for j,_,_ in self.labels]
        initial = tuple(profile[j] if (s,t) == (j,0) else 0 for j,s,t in self.labels)
        pending = deque([initial])
        self.rows = {}
        seen = {initial}
        while pending:
            state = pending.popleft()
            row = self._one_clause_row(state)
            self.rows[state] = row
            for neighbor in row:
                if neighbor not in seen:
                    seen.add(neighbor)
                    pending.append(neighbor)
        self.states = list(self.rows)
        factor = prod(factorial(v) for v in profile)
        self.weights = [factor*prod(g**c for g,c in zip(self.sizes,state))
                        //prod(factorial(c) for c in state) for state in self.states]

    def _one_clause_row(self, state):
        cost = sum(v*c for v,c in zip(self.cost,state))
        row = Counter()
        for i,names in enumerate(state):
            if names:
                for j in self.choices[i]:
                    if cost-self.cost[i]+self.cost[j] <= self.degree:
                        other = list(state)
                        other[i] -= 1
                        other[j] += 1
                        row[tuple(other)] += names*self.sizes[j]
        return row

    def passing_row(self, state, kernel):
        """Sum the Fourier kernel by destination orbit and number of changed packets."""
        empty = (0,)*len(state)
        current = {(empty,0,0): 1}
        for i, count in enumerate(state):
            for _ in range(count):
                updated = Counter()
                for (prefix,cost,changed), old in current.items():
                    for j in self.choices[i]:
                        new_cost = cost+self.cost[j]
                        if new_cost > self.degree:
                            continue
                        other = list(prefix)
                        other[j] += 1
                        key = tuple(other)
                        if i == j:
                            updated[key,new_cost,changed] += old
                        different = self.sizes[j]-int(i == j)
                        if different:
                            updated[key,new_cost,changed+1] += different*old
                current = updated
        row = Counter()
        for (other,_,changed), ways in current.items():
            row[other] += ways*kernel[changed]
        return row


def passing_kernel(n, degree):
    """8^n times each Fourier coefficient of the strict native pass indicator."""
    last = (3*n-1)//32
    result = []
    for touched in range(min(2*degree,n)+1):
        value = 0
        for a in range(min(touched,last)+1):
            inner = sum(comb(n-touched,b)*7**(n-touched-b)
                        for b in range(min(n-touched,last-a)+1))
            value += (-1)**(touched-a)*comb(touched,a)*inner
        result.append(value)
    return result


def strict_optimum(n, degree, cutoff, *, passing=False):
    """Test minimum mean < cutoff or, with passing=True, maximum pass > cutoff."""
    if n < 1 or not 0 <= degree <= 3*n:
        raise ValueError("invalid triple count or degree")
    cutoff = Fraction(cutoff)
    scale = 8**n if passing else 8
    kernel = passing_kernel(n,degree) if passing else None
    for profile in reference_profiles(n,degree):
        orbit = MaskOrbits(profile,degree)
        matrix = []
        for state,weight in zip(orbit.states,orbit.weights):
            row = orbit.passing_row(state,kernel) if passing else orbit.rows[state]
            matrix.append([weight*(row[other]-scale*cutoff*(state == other))
                           *(-1 if passing else 1) for other in orbit.states])
        if not is_psd(matrix):
            return True
    return False
