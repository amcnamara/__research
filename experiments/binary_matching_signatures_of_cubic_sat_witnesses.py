"""Characteristic-two matching charts with one optional terminal and signed cubic SAT controls."""

from itertools import combinations

from affine_overlap_cuts import basis
from parsimonious_tubes_for_planar_cubic_sat import PaddedSource


def pfaffian(field, matrix, indices):
    """Alternating elimination on the selected principal minor; the empty minor is one."""
    labels = list(indices)
    if len(labels)%2:
        return 0
    work = [[matrix[i][j] for j in labels] for i in labels]
    result = 1
    for i in range(0,len(work),2):
        j = next((j for j in range(i+1,len(work)) if work[i][j]),None)
        if j is None:
            return 0
        k = i+1
        work[j],work[k] = work[k],work[j]
        for row in work:
            row[j],row[k] = row[k],row[j]
        pivot = work[i][k]
        result = field.multiply(result,pivot)
        inv = field.power(pivot,field.size-2)
        for a in range(k+1,len(work)):
            left = field.multiply(work[i][a],inv)
            right = field.multiply(work[k][a],inv)
            for b in range(a+1,len(work)):
                update = field.multiply(left,work[k][b]) ^ field.multiply(right,work[i][b])
                work[a][b] ^= update
                work[b][a] = work[a][b]
    return result


class MatchingChart:
    """Recover all matching amplitudes from a supplied nonzero atom and its nearest neighbors."""

    def __init__(self, field, width, anchor, amplitude):
        self.field = field
        self.width = width
        self.anchor = anchor
        self.scale = amplitude(anchor)
        if not self.scale:
            raise ValueError("matching chart requires a nonzero anchor")
        inv = field.power(self.scale,field.size-2)
        self.matrix = [[0]*(width+1) for _ in range(width+1)]
        for i,j in combinations(range(width+1),2):
            mask = 1 << i
            if j != width:
                mask |= 1 << j
            v = field.multiply(inv,amplitude(anchor ^ mask))
            self.matrix[i][j] = self.matrix[j][i] = v

    def amplitude(self, word):
        delta = word ^ self.anchor
        sites = [i for i in range(self.width) if (delta >> i) & 1]
        if len(sites)%2:
            sites.append(self.width)
        return self.field.multiply(self.scale,pfaffian(self.field,self.matrix,sites))


def first_mismatch(field, table):
    """Return a concrete counterexample to the reconstructed chart, or None for membership."""
    if not table or len(table) & (len(table)-1):
        raise ValueError("expected a full Boolean table")
    anchor = next((i for i,x in enumerate(table) if x),None)
    if anchor is None:
        return None
    chart = MatchingChart(field,len(table).bit_length()-1,anchor,table.__getitem__)
    return next((x for x,v in enumerate(table) if chart.amplitude(x) != v),None)


def affine_pair_generated(width, generators):
    """Test the underlying binary affine support in polynomial time from a generating matrix."""
    original = basis(generators)
    if any(v < 0 or v.bit_length() > width for v in original):
        raise ValueError("affine generator outside the supplied cube")
    pivots = {v.bit_length():v for v in original}
    def contains(word):
        while word and word.bit_length() in pivots:
            word ^= pivots[word.bit_length()]
        return word == 0
    short = []
    for i in range(width):
        bit = 1 << i
        if contains(bit):
            short.append(bit)
        for j in range(i):
            pair = bit | (1 << j)
            if contains(pair):
                short.append(pair)
    return len(basis(short)) == len(original)


def signed_two_word_prism():
    prism = ((1,2,4),(2,3,5),(1,3,6),(1,4,6),(2,4,5),(3,5,6))
    return ((-1,-2,4),*prism[1:])


class PrismMultiplicityWire:
    """Opening a positive hexagonal prism gives two zero completions and one one completion."""
    rows = ((1,2,4),(2,3,5),(1,3,6),(1,4,6),(2,4,5),(3,5,6))
    output = 1
    edge = (0,0)


def four_extensions(rows, clause=0):
    """On a positive satisfiable cubic source this replaces one row's three wires."""
    if any(v <= 0 for row in rows for v in row):
        raise ValueError("the fourfold extension uses positive occurrences")
    return PaddedSource(rows,PrismMultiplicityWire(),((clause,i) for i in range(3))).rows
