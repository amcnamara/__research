"""Root-residual probabilities for series and parallel regions of signed additions."""

from fractions import Fraction as F
from random import SystemRandom

from sampling_closed_quaternary_additions import ClosedQuaternaryLaw


DIGITS = range(4)


def point(value):
    return tuple(F(i == value % 4) for i in DIGITS)


def convolve(a, b):
    return tuple(sum(a[x] * b[(z-x) % 4] for x in DIGITS) for z in DIGITS)


def transpose(matrix):
    return tuple(zip(*matrix))


def series(left, charge, right):
    # The internal equation is x+y+charge=0.
    middle = tuple(tuple(sum(charge[(-x-y) % 4] * right[y][b] for y in DIGITS)
                         for b in DIGITS) for x in DIGITS)
    return tuple(tuple(sum(left[a][x] * middle[x][b] for x in DIGITS)
                       for b in DIGITS) for a in DIGITS)


def parallel(left, right):
    return tuple(tuple(sum(left[x][y] * right[(a-x) % 4][(b-y) % 4]
                           for x in DIGITS for y in DIGITS) / 4
                       for b in DIGITS) for a in DIGITS)


def close_terminal(matrix, charge):
    # Columns are the endpoint to be closed, rows are the residual at the other end.
    return tuple(sum(matrix[a][b] * charge[-b % 4] for b in DIGITS) for a in DIGITS)


def _put(edges, u, v, matrix):
    if u > v:
        u, v, matrix = v, u, transpose(matrix)
    if (u, v) in edges:
        matrix = parallel(edges[u, v], matrix)
    edges[u, v] = matrix


def _pop(edges, u, v):
    if u < v:
        return edges.pop((u, v))
    return transpose(edges.pop((v, u)))


def quotient(law):
    """Independent charges and uniform-marginal edge pairs after forest elimination."""
    charges = {v: point(-target) for v, target in enumerate(law.target)}
    edges = {}
    for e, terms in zip(law.free, law.contributions, strict=True):
        (v, _), (w, _) = law.graph.uses[e]
        u, t = law.owner[v], law.owner[w]
        if u == t:
            noise = tuple(F(sum(d[u] == x for d in terms), 4) for x in DIGITS)
            charges[u] = convolve(charges[u], noise)
        else:
            matrix = [[F(0) for _ in DIGITS] for _ in DIGITS]
            for d in terms:
                matrix[d[u]][d[t]] += 1
            _put(edges, u, t, tuple(map(tuple, matrix)))
    return charges, edges


def suppress_regions(charges, edges, root=None):
    """Preserve normalized mass while suppressing leaves and two-neighbor vertices."""
    charges = dict(charges)
    edges = dict(edges)
    adjacent = {v: set() for v in charges}
    for u, v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    ready = [v for v in adjacent if v != root and len(adjacent[v]) <= 2]
    while ready:
        v = ready.pop()
        if v not in adjacent:
            continue
        if len(adjacent) == 1:
            break
        neighbors = sorted(adjacent.pop(v))
        if not neighbors:
            raise ValueError("the quotient must be connected")
        charge = charges.pop(v)
        u = neighbors[0]
        left = _pop(edges, u, v)
        for w in neighbors:
            adjacent[w].remove(v)
        if len(neighbors) == 1:
            charges[u] = convolve(charges[u], close_terminal(left, charge))
        else:
            w = neighbors[1]
            _put(edges, u, w, series(left, charge, _pop(edges, v, w)))
            adjacent[u].add(w)
            adjacent[w].add(u)
        ready.extend(w for w in neighbors if w != root and len(adjacent[w]) <= 2)
    return charges, edges


def root_distribution(charges, edges, root):
    """Return the exact four residual masses, or None if the root-preserving reduction stops."""
    charges, _ = suppress_regions(charges, edges, root)
    return charges[root] if len(charges) == 1 else None


class CertifiedTreeDraw:
    """Shared exact tree proposal and named balanced completion on a certified law."""

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            word = self.law.tree_trial(rng.randrange(4) for _ in self.law.chords)
            if word is not None:
                return self.law.named_word(word, rng.getrandbits(len(self.law.padding)))

    def physical_sampler(self, retained, *, tolerance=None):
        from completing_balanced_physical_witnesses import balanced_full_sampler
        return balanced_full_sampler(self.law.names, self.law.rows, retained, self.draw,
                                    tolerance=tolerance)


class SeriesParallelRootLaw(CertifiedTreeDraw):
    """Use the original fair spanning-tree trials once their passing support is certified."""

    def __init__(self, rows, *, names=None):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        charges, edges = quotient(self.law)
        root = self.law.owner[self.law.graph.order[0]]
        self.residual = root_distribution(charges, edges, root)
        if self.residual is None:
            raise ValueError("the quotient has an unreduced block")
        if not self.residual[0]:
            raise ValueError("the root equation is infeasible")
