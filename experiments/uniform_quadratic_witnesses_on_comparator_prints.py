"""Uniform quadratic preimages for the complete named words of alternating-size comparators."""

from random import SystemRandom

from single_order_quaternary_witnesses import DirectBooleanPrint


def _fixed(site, value):
    literal = site if value else -site
    return [(literal, a, b) for a in (1, -1) for b in (2, -2)]


def _less(previous, bit, bound_bit):
    return ((1-bit) | previous) if bound_bit else ((1-bit) & previous)


class ComparatorWitnesses:
    """Print a proper Boolean interval plus the two references of its pure degree-three compiler."""

    def __init__(self, total):
        if type(total) is not int or total < 3:
            raise ValueError("the interval needs at least one nonreference word")
        self.total = total
        self.bound = total-2
        self.width = max(2, self.bound.bit_length())
        previous = self.width+1
        self.formula = _fixed(previous, 0)
        for i in range(self.width):
            output = previous+1
            sites = (previous, i+1, output)
            for a in (0, 1):
                for x in (0, 1):
                    bad = (a, x, 1-_less(a, x, self.bound >> i & 1))
                    self.formula.append(tuple(-v if bit else v for v, bit in zip(sites, bad)))
            previous = output
        self.formula.extend(_fixed(previous, 1))
        self.printer = DirectBooleanPrint(self.formula)

    def named(self, label):
        if type(label) is not int or not 0 <= label < self.total:
            raise ValueError("label outside the printed interval")
        if label >= self.bound:
            phase = label-self.bound
            old = (1 << len(self.printer.logic.variables))-1 if phase else 0
            digits = self.printer.digits(phase, phase, old)
        else:
            old = label
            less = 0
            for i in range(self.width):
                less = _less(less, label >> i & 1, self.bound >> i & 1)
                old |= less << (self.width+i+1)
            digits = self.printer.digits(0, 1, old)
        return self.printer.named_word(digits)


class AlternatingQuadraticWitnesses:
    """Each orthogonality block supplies one mixed-radix digit with a uniform fiber."""

    def __init__(self, terms):
        if type(terms) is not int or terms < 2 or terms & (terms-1):
            raise ValueError("the number of alternating terms must be a power of two at least two")
        self.rank = terms.bit_length()-1
        self.widths = tuple(1 << (i+1) for i in range(self.rank))
        self.multiplicity_bits = sum(self.widths)-self.rank
        self.source = ComparatorWitnesses((4**terms-1)//3)

    @staticmethod
    def digit(width, x, y):
        limit = 1 << width
        if not 0 <= x < limit or not 0 <= y < limit or (x & y).bit_count() % 2:
            raise ValueError("each pair must be in range and orthogonal")
        return x if x else (y & 1)*limit

    def label(self, pairs):
        if len(pairs) != self.rank:
            raise ValueError("supply one pair per quadratic equation")
        label = 0
        place = 1
        for width, (x, y) in zip(self.widths, pairs):
            label += place*self.digit(width, x, y)
            place *= (1 << width)+1
        return label

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        pairs = []
        for width in self.widths:
            while True:
                x, y = rng.getrandbits(width), rng.getrandbits(width)
                if not (x & y).bit_count() % 2:
                    pairs.append((x, y))
                    break
        return self.source.named(self.label(pairs))
