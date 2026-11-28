"""Count literal clause losses in the four winding sectors of a supplied square torus."""

from fractions import Fraction
from functools import reduce
from math import lcm
from operator import xor
from random import SystemRandom

from affine_orbit_tests_for_native_pair_merges import parity
from optimal_source_words_from_regular_leaf_pairs import fwht
from planar_cold_clause_partition import COLD, characters, draw_tree_word, pack_couplings, unpack_eighths
from planar_physical_parity_joins import endpoints, orient_surface, triangle_decoration


def integer_pfaffian(matrix):
    """Signed fraction-free skew elimination, including simultaneous row and column pivots."""
    size = len(matrix)
    if size % 2:
        return 0
    if not size:
        return 1
    a = [row[:] for row in matrix]
    previous = sign = 1
    for i in range(0, size-2, 2):
        partner = next((j for j in range(i+1, size) if a[i][j]), None)
        if partner is None:
            return 0
        if partner != i+1:
            a[partner], a[i+1] = a[i+1], a[partner]
            for row in a:
                row[partner], row[i+1] = row[i+1], row[partner]
            sign = -sign
        pivot = a[i][i+1]
        for j in range(i+2, size):
            for k in range(j+1, size):
                value = pivot*a[j][k]-a[i][j]*a[i+1][k]+a[i][k]*a[i+1][j]
                a[j][k] = value//previous
                a[k][j] = -a[j][k]
        previous = pivot
    return sign*a[-2][-1]


class ToroidalEvenJoins:
    """Cubic dual with two cocycle periods and one flat representative per period."""

    def __init__(self, rotations, period_labels, representatives):
        self.rotations = tuple(map(tuple, rotations))
        edge_count = len(endpoints(self.rotations))
        if not self.rotations or any(len(row) != 3 for row in self.rotations):
            raise ValueError("expected a nonempty cubic dual")
        self.labels = tuple(period_labels)
        if len(self.labels) != edge_count or any(label not in range(4) for label in self.labels):
            raise ValueError("each edge needs a two-bit period label")
        self.ports, self.edges, self.cyclic = triangle_decoration(self.rotations, edge_count)
        self.tails, self.faces = orient_surface(self.cyclic, self.edges, 1)
        if any(sum(self.tails[e] == v for v, e in face) % 2 != 1 for face in self.faces):
            raise ValueError("the supplied cellular embedding has no odd-face orientation")
        self.size = len(self.cyclic)
        self.tagged = (0,)*self.size+self.labels
        if any(reduce(xor, (self.tagged[e] for _, e in face), 0) for face in self.faces):
            raise ValueError("period labels must vanish on every face boundary")
        self.reference_label = reduce(xor, self.labels, 0)
        self.reference_sign = self.matching_sign(self.matching(set()))
        if len(representatives) != 4:
            raise ValueError("each winding class needs a representative")
        self.signs = []
        for tag, selected in enumerate(representatives):
            if (not set(selected) <= set(range(edge_count))
                    or reduce(xor, (self.labels[e] for e in selected), 0) != tag):
                raise ValueError("a supplied winding representative has the wrong period")
            self.signs.append(self.reference_sign*self.matching_sign(self.matching(selected)))

    def matching(self, selected):
        matching = [self.size+e for e in range(len(self.ports)) if e not in selected]
        for i, face in enumerate(self.rotations):
            active = [j for j, e in enumerate(face) if e in selected]
            if not active:
                continue
            if len(active) != 2:
                raise ValueError("the selected difference word is odd on a triangle")
            a, b = active
            matching.append(3*i+(a if (a+1) % 3 == b else b))
        return matching

    def matching_sign(self, matching):
        seen = inversions = 0
        for edge in matching:
            a, b = sorted(self.edges[edge])
            inversions += self.tails[edge] != a
            for v in (a, b):
                inversions += (seen >> v).bit_count()
                seen |= 1 << v
        return 1-2*(inversions % 2)

    def pfaffians(self, fields, pins=None):
        """Return four signed evaluations, each normalized by its unpinned reference monomial sign."""
        if len(fields) != len(self.labels):
            raise ValueError("each edge needs a difference table")
        pins = dict(pins or {})
        if any(e not in range(len(fields)) or bit not in (0, 1) for e, bit in pins.items()):
            raise ValueError("invalid toroidal difference pin")
        weights = [1]*self.size
        scale = 1
        for e, (zero, one) in enumerate(fields):
            zero, one = Fraction(zero), Fraction(one)
            if min(zero, one) < 0:
                raise ValueError("the input edge weights must be nonnegative")
            denominator = lcm(zero.denominator, one.denominator)
            scale *= denominator
            zero = 0 if pins.get(e) == 1 else int(zero*denominator)
            one = 0 if pins.get(e) == 0 else int(one*denominator)
            weights.append(zero)
            for internal in self.cyclic[self.ports[e][0]][1:]:
                weights[internal] *= one
        values = []
        for twist in range(4):
            matrix = [[0]*self.size for _ in range(self.size)]
            for i, (a, b) in enumerate(self.edges):
                sign_bit = parity(twist & self.tagged[i]) ^ (self.tails[i] != a)
                value = weights[i]*(1-2*sign_bit)
                matrix[a][b] += value
                matrix[b][a] -= value
            fix = self.reference_sign*(1-2*parity(twist & self.reference_label))
            values.append(Fraction(fix*integer_pfaffian(matrix), scale))
        return values

    def sectors(self, fields, pins=None):
        transformed = fwht(self.pfaffians(fields, pins))
        counts = tuple(s*x/4 for s, x in zip(self.signs, transformed))
        if min(counts) < 0:
            raise ArithmeticError("the reference sign failed on a winding sector")
        return counts

    def defect_sectors(self, fields, preferred_one, pins=None):
        """Weights and pins index violated preferences; output sectors use their shifted periods."""
        preferred = set(preferred_one)
        if not preferred <= set(range(len(self.labels))):
            raise ValueError("invalid preferred edge")
        raw_fields = [pair[::-1] if e in preferred else pair for e, pair in enumerate(fields)]
        raw_pins = {e: b ^ (e in preferred) for e, b in (pins or {}).items()}
        sectors = self.sectors(raw_fields, raw_pins)
        shift = reduce(xor, (self.labels[e] for e in preferred), 0)
        return tuple(sectors[tag ^ shift] for tag in range(4))


class SquareTorus:
    """A rectangular cellular embedding with one neutral diagonal per square."""

    def __init__(self, sites):
        self.sites = tuple(map(tuple, sites))
        height = len(self.sites)
        width = len(self.sites[0]) if height else 0
        if min(width, height) < 3 or any(len(row) != width for row in self.sites):
            raise ValueError("the supplied torus needs at least three rows and three columns")
        names = {v for row in self.sites for v in row}
        if len(names) != width*height or any(type(v) != int or v <= 0 for v in names):
            raise ValueError("the grid needs distinct positive old variable names")
        self.names = names
        self.edges = []
        self.index = {}
        self.crossings = []
        labels = []
        triangles = []
        for i, row in enumerate(self.sites):
            for j, v in enumerate(row):
                a = row[(j+1) % width]
                b = self.sites[(i+1) % height][j]
                c = self.sites[(i+1) % height][(j+1) % width]
                cross_x, cross_y = int(j+1 == width), 2*int(i+1 == height)
                for other, crossing, label in ((a, cross_x, int(i == 0)), (b, cross_y, 2*int(j == 0)),
                                               (c, cross_x | cross_y, 0)):
                    pair = tuple(sorted((v, other)))
                    self.index[pair] = len(self.edges)
                    self.edges.append(pair)
                    self.crossings.append(crossing)
                    labels.append(label)
                triangles.extend(((v, a, c), (v, c, b)))
        rotations = [tuple(self.index[tuple(sorted((a, b)))] for a, b in zip(face, face[1:]+face[:1]))
                     for face in triangles]
        reps = [{e for e, crossing in enumerate(self.crossings) if parity(s & crossing)} for s in range(4)]
        self.joins = ToroidalEvenJoins(rotations, labels, reps)
        self.tree = []
        for i, row in enumerate(self.sites):
            pairs = ([(self.sites[i-1][0], row[0])] if i else [])+list(zip(row, row[1:]))
            for a, b in pairs:
                self.tree.append((a, b, self.index[tuple(sorted((a, b)))]))


class TorusClauseLoss:
    def __init__(self, clauses, grid, variables=None):
        clauses = tuple(tuple(row) for row in clauses)
        self.grid = grid
        self.clause_count = len(clauses)
        self.names, terms = characters(clauses, variables)
        if not grid.names <= set(self.names):
            raise ValueError("all supplied grid spins must be declared old variables")
        constant = terms.pop((), 0)
        if not terms.keys() <= grid.index.keys():
            raise ValueError("expected field-free pair terms on the supplied torus")
        self.digit, self.ceiling, self.unit, degree, self.fields = pack_couplings(
            constant, terms, grid.edges, len(grid.names))
        self.stride = degree+1
        self.free = tuple(v for v in self.names if v not in grid.names)
        self.lifts = 1 << (1+len(self.free))

    def sector_histograms(self, pins=None):
        results = []
        for encoded in self.grid.joins.sectors(self.fields, pins):
            counts = unpack_eighths(encoded, self.digit, self.ceiling, self.unit, self.stride, self.lifts)
            results.append(counts)
        return tuple(results)

    def histogram(self, pins=None):
        periodic = self.sector_histograms(pins)[0]
        if any(k % 8 or not 0 <= k <= 8*self.clause_count for k in periodic):
            raise ArithmeticError("periodic spins must have a native integer loss")
        return {k//8: n for k, n in periodic.items()}

    def partition(self, eta=COLD, *, max_loss=None, pins=None):
        eta = Fraction(eta)
        if eta < 0:
            raise ValueError("negative native clause activity")
        return sum((n*eta**k for k, n in self.histogram(pins).items() if max_loss is None or k <= max_loss),
                   Fraction(0))

    def draw(self, eta=COLD, rng=None, *, max_loss=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        def mass_at(chosen):
            return self.partition(eta, pins=chosen, max_loss=max_loss)
        return draw_tree_word(self.grid.tree, self.free, {}, mass_at, rng, pins)
