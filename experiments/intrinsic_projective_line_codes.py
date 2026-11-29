"""Recover a binary projective-line code in arbitrary record coordinates from its minimum words."""

from functools import reduce
from itertools import combinations
from operator import or_

from equality_sign_queries import rank
from projective_line_native_profiles import ProjectiveLines
from sampling_separable_native_loss import active_bits
from visible_sharing import kernel_basis


class LineCodeAtlas:
    """Verify a shortest-word certificate and give a two-way record coordinate permutation."""

    def __init__(self, generators, minimum_words):
        generators, minimum_words = tuple(generators), tuple(minimum_words)
        p = len(minimum_words)
        if p < 7 or (p+1) & p:
            raise ValueError("the point count must be two to a power minus one")
        s = (p+1).bit_length()-1
        if any(type(w) is not int or w < 0 for w in generators+minimum_words):
            raise ValueError("expected binary record words")
        if any(w.bit_count() != p//2 for w in minimum_words):
            raise ValueError("a proposed minimum word has the wrong weight")
        if any((u & v).bit_count() != 1 for u, v in combinations(minimum_words, 2)):
            raise ValueError("each pair of point stars must have exactly one common record")
        if rank(minimum_words) != p-s or rank(generators) != p-s or rank(generators+minimum_words) != p-s:
            raise ValueError("the minimum words must generate the input code at its projective rank")
        self.active = reduce(or_, generators, 0)
        records = tuple(active_bits(self.active))
        if len(records) != p*(p-1)//6:
            raise ValueError("incorrect number of active record coordinates")
        incidence = [sum(((w >> i) & 1) << j for j, w in enumerate(minimum_words)) for i in records]
        if any(row.bit_count() != 3 for row in incidence):
            raise ValueError("each active record must occur in exactly three point stars")
        kernel = kernel_basis(incidence, p)
        labels = [sum(((w >> i) & 1) << j for j,w in enumerate(kernel)) for i in range(p)]
        if set(labels) != set(range(1, p+1)):
            raise ValueError("the Steiner points do not have distinct nonzero binary labels")
        self.geometry = ProjectiveLines(s)
        self.to_line = {}
        self.to_record = [None]*len(records)
        for i, row in zip(records, incidence):
            a, b, c = (labels[j] for j in active_bits(row))
            if a ^ b != c:
                raise ValueError("the star certificate does not give binary projective lines")
            line = self.geometry.line_index(a, b)
            self.to_line[i] = line
            self.to_record[line] = i

    def canonical(self, record_word):
        if type(record_word) is not int or record_word < 0 or record_word & ~self.active:
            raise ValueError("a bit lies outside the active record coordinates")
        return sum(1 << self.to_line[i] for i in active_bits(record_word))

    def original(self, line_word):
        if type(line_word) is not int or not 0 <= line_word < 1 << len(self.to_record):
            raise ValueError("a bit lies outside the projective line coordinates")
        return sum(1 << self.to_record[i] for i in active_bits(line_word))
