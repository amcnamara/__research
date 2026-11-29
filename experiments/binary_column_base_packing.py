"""Find disjoint column bases and sample a dual word from their product-law mixture."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from passive_packet_perfect_sample import coin


def set_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


class LinearBasis:
    """Maintain binary pivots with the names of the columns in their expansions."""

    def __init__(self):
        self.pivots = {}

    def reduce(self, vector):
        expression = 0
        while vector:
            k = vector.bit_length()-1
            if k not in self.pivots:
                break
            pivot, used = self.pivots[k]
            vector ^= pivot
            expression ^= used
        return vector, expression

    def insert(self, vector, name):
        residual, expression = self.reduce(vector)
        if residual:
            self.pivots[residual.bit_length()-1] = residual, expression ^ (1 << name)
        return bool(residual)


@dataclass(frozen=True)
class ColumnPacking:
    bases: tuple
    obstruction: frozenset


def pack_copies(columns, rank, copies, *, cover=False):
    """Pack disjoint bases, or partition every element into independent sets when cover is set."""
    if copies < 0:
        raise ValueError("the requested number of bases must be nonnegative")
    groups = [set() for _ in range(copies)]
    spans = [LinearBasis() for _ in groups]
    owner = {}
    capacity = len(columns) if cover else copies*rank
    for element, vector in columns.items():
        for j, span in enumerate(spans):
            if len(groups[j]) < rank and span.insert(vector, element):
                groups[j].add(element)
                owner[element] = j
                break
        if len(owner) == capacity:
            break

    while len(owner) < capacity:
        previous = {e: None for e in columns if e not in owner}
        queue = deque(previous)
        endpoint = None
        while queue and endpoint is None:
            element = queue.popleft()
            for j, span in enumerate(spans):
                if owner.get(element) == j:
                    continue
                residual, circuit = span.reduce(columns[element])
                if residual:
                    endpoint = element, j
                    break
                for other in set_bits(circuit):
                    if other not in previous:
                        previous[other] = element
                        queue.append(other)
        if endpoint is None:
            return None, frozenset(previous)
        element, destination = endpoint
        changed = set()
        while element is not None:
            original = owner.get(element)
            if original is not None:
                groups[original].remove(element)
            groups[destination].add(element)
            changed.add(destination)
            owner[element] = destination
            element, destination = previous[element], original
        for j in changed:
            spans[j] = LinearBasis()
            for e in groups[j]:
                if not spans[j].insert(columns[e], e):
                    raise ArithmeticError("the shortest exchange path did not preserve independence")
    return tuple(tuple(sorted(group)) for group in groups), None


def maximum_packing(columns, rank):
    """Find maximum cardinality and a directly checkable obstruction to one more basis."""
    if rank < 0 or any(i < 0 or value <= 0 or value.bit_length() > rank
                       for i, value in columns.items()):
        raise ValueError("expected nonzero binary columns on the named rank coordinates")
    if not rank:
        return ColumnPacking((), frozenset())
    upper = len(columns)//rank
    if not upper:
        return ColumnPacking((), frozenset())
    bases, obstruction = pack_copies(columns, rank, upper)
    if bases is not None:
        return ColumnPacking(bases, frozenset())
    low, high, best = 0, upper, ()
    while high-low > 1:
        middle = (low+high)//2
        trial, failure = pack_copies(columns, rank, middle)
        if trial is None:
            high, obstruction = middle, failure
        else:
            low, best = middle, trial
    return ColumnPacking(best, obstruction)


def dual_units(columns):
    """u is the xor of units j for which the requested bit u·column[j] equals one."""
    width = len(columns)
    span = LinearBasis()
    for j, vector in enumerate(columns):
        if vector <= 0 or vector.bit_length() > width or not span.insert(vector, j):
            raise ValueError("expected a full binary basis")
    forms = []
    for j in range(width):
        vector, rhs = span.pivots[j]
        for k in set_bits(vector ^ (1 << j)):
            rhs ^= forms[k]
        forms.append(rhs)
    return tuple(sum(((form >> j) & 1) << k for k, form in enumerate(forms))
                 for j in range(width))


class BasisEnvelope:
    """An evaluable mixture dominating every dual Fourier term of the physical exterior."""

    def __init__(self, columns, rank, bases, eta):
        self.blocks = []
        self.units = []
        used = set()
        for block in bases:
            if len(block) != rank or len(set(block)) != rank or used.intersection(block):
                raise ValueError("expected disjoint bases of the check space")
            vectors = tuple(columns[i] for i in block)
            self.units.append(dual_units(vectors))
            self.blocks.append(vectors)
            used.update(block)
        if not self.blocks or not 0 <= eta < 1:
            raise ValueError("a nonempty basis packing and a parity bound below one are required")
        self.rate = Fraction(eta)**len(self.blocks)
        self.normalizer = (1+self.rate)**rank
        self.lower = (1-self.rate)**rank
        self.powers = tuple(self.rate**j for j in range(rank+1))

    def weight(self, dual):
        total = sum(self.powers[sum((dual & v).bit_count()%2 for v in block)]
                    for block in self.blocks)
        return total / len(self.blocks)

    def propose(self, rng):
        units = self.units[rng.randrange(len(self.units))]
        odds = self.rate / (1+self.rate)
        dual = 0
        for unit in units:
            if coin(odds, rng):
                dual ^= unit
        return dual, self.weight(dual)

    def light_words(self, height):
        """Nonzero dual words whose image has weight at most height on at least one basis."""
        rank = len(self.units[0])
        if height == rank:
            yield from range(1, 1 << rank)
            return
        seen = set()
        for units in self.units:
            for size in range(1, height+1):
                for chosen in combinations(units, size):
                    word = 0
                    for unit in chosen:
                        word ^= unit
                    if word not in seen:
                        seen.add(word)
                        yield word
