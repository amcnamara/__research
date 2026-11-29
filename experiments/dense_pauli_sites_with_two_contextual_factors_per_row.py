"""Connected degree-thirty SAT stars with dense given axes and exactly computable positive loss."""

from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from random import Random

from check_tensor_products_of_small_pauli_line_tests import packed
from coupled_two_qubit_tables_for_strict_pauli_lines import layer_tables
from rounding_named_pauli_clause_measurements import lines, multiply, symplectic


def square_rows():
    square = ((4, 8, 12), (2, 1, 3), (6, 9, 15))
    contexts = []
    for column, number in product(range(2), range(3)):
        roles = [0]*3
        for k in range(3):
            i, j = (k, number) if column else (number, k)
            roles[(j-i) % 3] = square[i][j]
        contexts.append(roles)
    return contexts


def cell_contexts(r, rng):
    primary, secondary = rng.sample(range(r), 2)
    frames = layer_tables()[-1]
    frame = rng.choice(frames)[0]
    strict = [p for a, b, c, _ in lines(2) for p in permutations((a, b, c))]
    fixed = []
    for i in range(r):
        if i == secondary:
            fixed.append(rng.choice(strict))
        else:
            a = rng.randrange(1, 16)
            zero = rng.randrange(3)
            fixed.append(tuple(0 if j == zero else a for j in range(3)))
    return [tuple(tuple(frame[row[j]][0] if i == primary else fixed[i][j] for i in range(r))
                  for j in range(3)) for row in square_rows()]


def local_phase(a, b):
    return sum(multiply(x, y, 2)//2 for x, y in zip(a, b)) % 2


def bridge_coordinate(a, b):
    if a == b:
        return a or 1
    if not a or not b:
        return a or b
    return 0


class DenseStars:
    def __init__(self):
        self.rows = []
        self.digits = {}
        self.primary = []
        self.cells = []

    def site(self, digits):
        name = len(self.digits)+1
        self.digits[name] = tuple(digits)
        return name

    def star(self, q, fixed, rng):
        pivot = self.site(q)
        counts = [0, 0]
        for a, b, side, left in fixed:
            counts[side] += 1
            k = local_phase(self.digits[a], self.digits[b])
            self.rows.append(((-1)**side*pivot, (-1)**left*a, (-1)**(1 ^ k ^ side ^ left)*b))
        first, second, _, _ = fixed[0]
        a, b = self.digits[first], self.digits[second]
        k = local_phase(a, b)
        for side in (0, 1):
            for _ in range(15-counts[side]):
                left = rng.randrange(2)
                self.rows.append(((-1)**side*pivot, (-1)**left*self.site(a),
                                  (-1)**(1 ^ k ^ side ^ left)*self.site(b)))

    def cell(self, r, rng):
        contexts = cell_contexts(r, rng)
        names = [{t: self.site(t) for t in sorted({row[j] for row in contexts})} for j in (0, 1)]
        by_pivot = defaultdict(list)
        for a, b, q in contexts:
            by_pivot[q].append((names[0][a], names[1][b]))
        start = len(self.rows)
        for q, edges in by_pivot.items():
            assert len(edges) == 2
            for side, left, other in product(range(2), repeat=3):
                self.star(q, [(*edges[0], side, left), (*edges[1], 1-side, other)], rng)
        self.primary.append(tuple(v for bank in names for v in bank.values()))
        self.cells.append((start, len(self.rows)))

    def bridge(self, left, right, min_weight, rng):
        for x, y in product(left, right):
            a, b = self.digits[x], self.digits[y]
            # A nonzero connector direction has to be compatible with both degenerate pairs.
            q = tuple(bridge_coordinate(u, v) for u, v in zip(a, b))
            c, d = [tuple(u ^ t for u, t in zip(v, q)) for v in (a, b)]
            if min(sum(z != 0 for z in v) for v in (q, c, d)) >= min_weight:
                self.star(q, [(x, self.site(c), 0, 0), (y, self.site(d), 1, 0)], rng)
                return
        raise ValueError("these two small cells admit no connector of the requested density")

    def disguised_directions(self, rng):
        r = len(self.digits[1])
        width = 2*r
        transvections = [rng.randrange(1, 1 << (2*width)) for _ in range(6*width)]
        @lru_cache(None)
        def image(digits):
            v = packed(digits, 2)
            for t in transvections:
                if symplectic(t, v, width):
                    v ^= t
            return v
        return {name: image(d) for name, d in self.digits.items()}


def growing_stars(r, cells, seed):
    rng = Random(seed)
    printer = DenseStars()
    for _ in range(cells):
        printer.cell(r, rng)
    for first, second in zip(printer.primary, printer.primary[1:]):
        printer.bridge(first, second, max(2, r//5), rng)
    return printer
