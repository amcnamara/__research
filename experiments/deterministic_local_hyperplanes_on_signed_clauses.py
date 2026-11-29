"""Deterministic chamber search for rational radial filters on signed triples."""

from collections import defaultdict, deque
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial, gcd, isqrt, lcm
from random import Random


def loss(rows, word):
    """Number of received clauses whose three actual literals are false."""
    return sum(all(word[abs(lit)] == (lit < 0) for lit in row) for row in rows)


def _check_clause_balls(incidence, clauses, radius):
    """Test induced incidence balls around clauses. All boundary sites have one parity."""
    for i in range(len(clauses)):
        center = -i-1
        parent = {center: None}
        queue = deque([(center, 0)])
        while queue:
            v, distance = queue.popleft()
            if distance == 2*radius+1:
                continue
            for w in incidence[v]:
                if w == parent[v]:
                    continue
                if w in parent:
                    raise ValueError("a clause-centered incidence ball contains a cycle")
                parent[w] = v
                queue.append((w, distance+1))


@cache
def _four_squares(n):
    """A short integer vector with squared length n, by two sums of two squares."""
    pairs = {}
    for a in range(isqrt(n)+1):
        for b in range(isqrt(n-a*a)+1):
            pairs.setdefault(a*a+b*b, (a, b))
    for left, pair in pairs.items():
        if n-left in pairs:
            return tuple(x for x in pair + pairs[n-left] if x)
    raise ArithmeticError("missing four-square representation")


def _padding_shell(degree, deficit, depth):
    # At a real boundary site all artificial labels with the same positive
    # depth have the same path sign and coefficient as seen from any real root.
    branch = 2*(degree-1)
    small = 2*deficit * branch**((depth-1) % 2)
    scale = branch**((depth-1)//2)
    return tuple(scale*x for x in _four_squares(small))


def _signed_forms(names, neighbors, deficits, degree, shell):
    forms = {}
    radius = len(shell)-1
    for root in names:
        form = {}
        seen = {root}
        queue = deque([(root, 0, 1)])
        while queue:
            v, distance, sign = queue.popleft()
            if shell[distance]:
                form[v, 0, 0] = sign*shell[distance]
            if deficits[v]:
                for depth in range(1, radius-distance+1):
                    coefficient = sign*shell[distance+depth]
                    if coefficient:
                        for j, weight in enumerate(_padding_shell(degree, deficits[v], depth)):
                            form[v, depth, j] = coefficient*weight
            if distance < radius:
                for w, edge_sign in neighbors[v]:
                    if w not in seen:
                        seen.add(w)
                        queue.append((w, distance+1, sign*edge_sign))
        if not form:
            raise ValueError("the supplied shells give a zero form at a site")
        forms[root] = form
    return forms


def _color_clause_supports(rows, labels):
    # Store which clauses need a label. A bit mask per clause replaces its
    # explicit clique, which can be much larger than its list of labels.
    appearances = defaultdict(list)
    for i, row in enumerate(rows):
        union = set().union(*(labels[abs(lit)] for lit in row))
        for label in union:
            appearances[label].append(i)
    occupied = [0]*len(rows)
    colors = {}
    for label in sorted(appearances):
        used = 0
        for i in appearances[label]:
            used |= occupied[i]
        first_free = (used+1) & ~used
        colors[label] = first_free.bit_length()-1
        for i in appearances[label]:
            occupied[i] |= first_free
    return colors


def _integer_directions(dimension, bound):
    """Enumerate the integer box in increasing max norm, without materializing a side."""
    for radius in range(1, bound+1):
        point = [-radius]*dimension
        while True:
            if any(abs(x) == radius for x in point):
                yield tuple(point)
            j = dimension-1
            while j >= 0 and point[j] == radius:
                point[j] = -radius
                j -= 1
            if j < 0:
                break
            point[j] += 1


class ColoredShellForms:
    """Exact signed site forms, with independent Gaussian coordinates within each clause.

    Coefficients are per variable site at distances 0 through R in the primal
    graph. One positive common rescaling makes them primitive integers. A
    padding label (v, d, j) belongs to the d-th artificial shell at real site v.
    """

    def __init__(self, rows, degree, coefficients):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row) != 3 or any(type(a) is not int or not a for a in row)
                                or len(set(map(abs, row))) != 3 for row in self.rows):
            raise ValueError("expected nonempty proper signed integer triples")
        if type(degree) is not int or degree < 1:
            raise ValueError("expected a positive integer degree cap")
        rational = tuple(Fraction(c) for c in coefficients)
        if not any(rational):
            raise ValueError("expected a nonzero rational shell profile")
        denominator = lcm(*(x.denominator for x in rational))
        shell = tuple(int(x*denominator) for x in rational)
        divisor = gcd(*shell)
        self.shell = tuple(x//divisor for x in shell)
        self.degree, self.radius = degree, len(shell)-1

        incidence, neighbors = defaultdict(list), defaultdict(list)
        for i, row in enumerate(self.rows):
            for a in row:
                incidence[abs(a)].append(-i-1)
                incidence[-i-1].append(abs(a))
            for a, b in permutations(row, 2):
                neighbors[abs(a)].append((abs(b), 1 if (a < 0) == (b < 0) else -1))
        self.names = tuple(sorted(neighbors))
        deficits = {v: degree-len(incidence[v]) for v in self.names}
        if min(deficits.values()) < 0:
            raise ValueError("degree cap is below a received site degree")
        _check_clause_balls(incidence, self.rows, self.radius)
        self.labels = _signed_forms(self.names, neighbors, deficits, degree, self.shell)
        self.colors = _color_clause_supports(self.rows, self.labels)
        self.color_count = max(self.colors.values())+1
        self.forms = {v: {self.colors[key]: value for key, value in form.items()}
                      for v, form in self.labels.items()}

    @property
    def bound(self):
        """Cramer bound for an integer representative of every open sign chamber."""
        # Minimize t with signed form >= 1 and -t <= x_i <= t. At an optimal
        # vertex, Cramer's numerator has one RHS column bounded by 1 and C
        # coefficient columns bounded by H. Clear the common determinant.
        height = max(abs(x) for form in self.forms.values() for x in form.values())
        return factorial(self.color_count+1) * height**self.color_count

    def word(self, direction):
        """Return the sign word, or None if the direction lies on a site hyperplane."""
        direction = tuple(Fraction(x) if type(x) is not int else x for x in direction)
        if len(direction) != self.color_count:
            raise ValueError("direction must have one coordinate per color")
        result = {}
        for v, form in self.forms.items():
            value = sum(weight*direction[color] for color, weight in form.items())
            if not value:
                return None
            result[v] = int(value < 0)
        return result

    def _check_direction(self, direction):
        word = self.word(direction)
        if word is None:
            return None
        if 32*loss(self.rows, word) < 3*len(self.rows):
            return word
        complement = {v: 1-bit for v, bit in word.items()}
        if 32*loss(self.rows, complement) < 3*len(self.rows):
            return complement
        return None

    def passing_word(self):
        """Return a verified strict 3s/32 passer, or None after exhausting the chambers."""
        n = self.color_count
        result = self._check_direction((1,)*n)
        if result is not None:
            return result
        # Fixed exploratory directions only change the order of the search.
        rng = Random(73457)
        for _ in range(32):
            result = self._check_direction(tuple(rng.randrange(-31, 32) for _ in range(n)))
            if result is not None:
                return result
        for direction in _integer_directions(n, self.bound):
            result = self._check_direction(direction)
            if result is not None:
                return result
        return None


def passing_word(rows, degree, coefficients):
    return ColoredShellForms(rows, degree, coefficients).passing_word()
