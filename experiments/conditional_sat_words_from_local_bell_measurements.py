"""Conditional expectation for a source word measured in disjoint ternary Bell blocks."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, prod

from full_support_on_regular_column_directions import echelon
from sampler_local_views import mgg_edges


def row_walk(rows):
    """Lazy Gabber–Galil on a padded square. Keep loops and labeled multiplicities."""
    side = isqrt(rows - 1) + 1
    neighbors = [[] for _ in range(side**2)]
    for v, w in mgg_edges(side):
        neighbors[v].append(w)
        neighbors[w].append(v)
    for v, targets in enumerate(neighbors):
        targets.extend([v] * (16 - len(targets)))
    return neighbors


def walk_row_sets(rows, length):
    if not rows or length < 1:
        raise ValueError("a walk needs at least one source row and one visit")
    edges = row_walk(rows)
    layer = Counter((v, frozenset([v % rows])) for v in range(len(edges)))
    for _ in range(1, length):
        nxt = Counter()
        for (v, seen), count in layer.items():
            for w in edges[v]:
                nxt[w, seen | {w % rows}] += count
        layer = nxt
    result = Counter()
    for (_, seen), count in layer.items():
        result[seen] += count
    return result


def phase_image(directions, prefix):
    """Enumerate the affine image on just these physical directions, with equal weights."""
    if not directions:
        return [()]
    rank = len(directions[0])
    columns = list(zip(*directions))
    origin = tuple(sum(a * b for a, b in zip(prefix, v)) % 3 for v in directions)
    basis, pivots = echelon(columns[len(prefix):rank], len(directions), 3)
    return [tuple((start + sum(c * row[j] for c, row in zip(coefficients, basis))) % 3
                  for j, start in enumerate(origin))
            for coefficients in product(range(3), repeat=len(pivots))]


class BellWalkVerifier:
    """Block (v,g,b) measures the repeated direction v in Bell basis g, then XORs b."""

    def __init__(self, clauses, blocks, length):
        self.blocks = tuple(blocks)
        self.rank = len(blocks[0][0])
        paths = walk_row_sets(len(clauses), length)
        self.normalizer = sum(paths.values())
        self.scores = {}
        for seen, count in paths.items():
            scope = tuple(sorted({abs(lit) - 1 for i in seen for lit in clauses[i]}))
            if scope not in self.scores:
                self.scores[scope] = defaultdict(int)
            for labels in product(range(2), repeat=len(scope)):
                word = {j: label ^ blocks[j][2] for j, label in zip(scope, labels)}
                if all(any(word[abs(lit)-1] ^ (lit < 0) for lit in clauses[i]) for i in seen):
                    self.scores[scope][labels] += count

    def value(self, phase_prefix=(), outcome_prefix=()):
        """Expected passing fraction with fixed phase prefix and assigned block outcomes."""
        total = Fraction(0)
        for scope, scores in self.scores.items():
            free = [j for j in scope if j >= len(outcome_prefix)]
            images = phase_image([self.blocks[j][0] for j in free], phase_prefix)
            subtotal = 0
            for label, count in scores.items():
                if any(label[i] != outcome_prefix[j] for i, j in enumerate(scope)
                       if j < len(outcome_prefix)):
                    continue
                outcomes = [bit for j, bit in zip(scope, label) if j >= len(outcome_prefix)]
                for image in images:
                    ones = [0 if z == self.blocks[j][1] else 3 for j, z in zip(free, image)]
                    subtotal += count * prod(w if bit else 8 - w for w, bit in zip(ones, outcomes))
            total += Fraction(subtotal, len(images) * 8**len(free))
        return total / self.normalizer

    def recover(self):
        phase, outcomes = (), ()
        history = [self.value()]
        for _ in range(self.rank):
            score, label = max((self.value(phase + (a,), ()), a) for a in range(3))
            phase += (label,)
            history.append(score)
        for v, basis, _ in self.blocks:
            z = sum(a*b for a, b in zip(phase, v)) % 3
            allowed = (0,) if z == basis else (0, 1)
            score, label = max((self.value(phase, outcomes + (a,)), a) for a in allowed)
            outcomes += (label,)
            history.append(score)
        word = tuple(label ^ block[2] for label, block in zip(outcomes, self.blocks))
        return word, phase, outcomes, history
