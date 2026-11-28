"""Connected native inputs and exact comparators for the three-forbidden-corner test."""

from collections import Counter
from fractions import Fraction as F
from math import prod
from random import SystemRandom

from perfect_fano_winding import exact_choice
from winding_at_signed_five_row_junctions import (
    BITS, COLD, TRIPLES, complete_source_word, corner_table, thermal_table,
)


CORNERS = tuple(x for x in TRIPLES if sum(x) == 1)


def complement(x):
    return tuple(1-b for b in x)


def deficit(p):
    """Signed complementary-product difference for the 000/111 pair."""
    return p[(0, 0, 0)]*p[(1, 1, 1)]-sum(p[x]*p[complement(x)] for x in CORNERS)


def normalized(raw):
    z = sum(raw.values())
    return {x: v/z for x, v in raw.items()}


def filled_winding_table(p):
    """Raise the three singleton masses by the same amount to reach the winding boundary."""
    add = deficit(p)/sum(p[complement(x)] for x in CORNERS)
    if add <= 0:
        raise ValueError("the supplied distribution needs a positive complementary deficit")
    return normalized({x: v+add if x in CORNERS else v for x, v in p.items()})


def signed_row(scope, corner):
    return tuple(-v if bit else v for v, bit in zip(scope, corner))


class MarkedLadder:
    def __init__(self, k, far=False, interacting=False):
        if k < 4 or (interacting and k < 16):
            raise ValueError("use at least eight vertices, or 32 for the fully interacting construction")
        self.k = k
        v = 2*k
        self.layout = [((i-1) % v+1, i+1, v+i%k+1) for i in range(v)]
        neighbors = [{(i-1) % v, (i+1) % v, (i+k) % v} for i in range(v)]
        remaining = set(range(v))
        self.marked = []
        for _ in range(max(1, v//(32 if interacting else 10))):
            picked = min(remaining)
            self.marked.append(picked)
            remaining -= {picked} | neighbors[picked] | set.union(*(neighbors[j] for j in neighbors[picked]))
        selected = {edge for i in self.marked for edge in self.layout[i]}
        self.factors = []
        self.fields = {j: [] for j in range(1, 3*k+1) if j not in selected}
        self.rows = []
        self.interacting = interacting
        for i, scope in enumerate(self.layout):
            if i in self.marked:
                corners = CORNERS
            else:
                other = (i+k) % v
                pos = 2 if other not in self.marked else 0
                site = scope[pos]
                assert site not in selected
                preferred = int(far and other not in self.marked and i >= k)
                self.fields[site].append(preferred)
                corners = [x for x in TRIPLES if x[pos] != preferred]
                if interacting:
                    corners.append((1, 1, 1))
            self.factors.append(Counter(corners))
            self.rows.extend(signed_row(scope, x) for x in corners)

    def independent_law(self, decorated=False, t=COLD):
        if self.interacting:
            raise ValueError("the fully interacting law requires the exterior-conditional argument")
        return IndependentTriples(self, decorated, t)


class IndependentTriples:
    def __init__(self, model, decorated, t):
        self.model, self.decorated, self.t = model, decorated, F(t)
        hs = thermal_table(decorated, self.t)
        f = corner_table(Counter(CORNERS), hs)
        self.local = normalized(f)
        self.windable = filled_winding_table(self.local)
        self.single_moment = sum(p**2/self.windable[x] for x, p in self.local.items())
        good, bad = hs[1]*hs[2]**2*hs[3], hs[0]*hs[1]**2*hs[2]
        self.unary = {i: [prod(good if b == a else bad for a in pins) for b in BITS]
                      for i, pins in model.fields.items()}
        self.source_partition = sum(f.values())**len(model.marked)*prod(sum(u) for u in self.unary.values())

    def native_draw(self, winding=False, rng=None):
        rng = SystemRandom() if rng is None else rng
        local = self.windable if winding else self.local
        bits = {v: exact_choice(BITS, weights, rng) for v, weights in self.unary.items()}
        for i in self.model.marked:
            x = exact_choice(TRIPLES, tuple(local[x] for x in TRIPLES), rng)
            bits.update(zip(self.model.layout[i], x))
        return complete_source_word(self.model.rows, self.decorated, self.t, bits, rng)
