"""Exact active-gauge activities on packet-ordered signed expander controls."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from interior_selector_marginal import A, W, bridge, mul, private
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges
from signed_expander_passive_escape import matrix_product, regular_double, tiny_ring


def factors(x, y, s, t, lam):
    return sum(lam**(packet(s, g, x, y)+packet(t, h, 1-x, 1-y)).count(0)
               for g, h in product(range(2), repeat=2))


def isolated_double():
    n, edges = regular_double(2)
    ns = 81
    sel_edges = mgg_edges(9)
    lam, coupling = F(1, 16), 3
    t = 2*lam/(1+lam**2)
    ref = (1+lam)*(1+lam**2)
    table = {row: factors(*row, lam) for row in product(range(2), repeat=4)}
    rng = Random(1907)
    count = 0
    for which in range(2):
        gauge = [int(i >= n//2)^which for i in range(n)]
        for mask in range(1 << n):
            defects = [mask >> i & 1 for i in range(n)]
            word = [a^b for a, b in zip(gauge, defects)]
            inactive = set(rng.sample(range(ns), rng.randrange(1+ns//2)))
            tau = [int(i not in inactive) for i in range(ns)]
            for swapped in (0, 1):
                local = F(1)
                missed = 0
                boundary = sum(defects[i] != defects[j] for i, j in edges)
                for j, (a, b) in enumerate(edges):
                    slots = (n+2*j+swapped, n+2*j+1-swapped)
                    local *= table[word[a], word[b], tau[slots[0]], tau[slots[1]]]/ref
                    if word[a] == word[b] and slots[word[a]] in inactive:
                        missed += 1
                p = sum(word[i] for i in range(n) if i in inactive)
                cut = sum(tau[i] != tau[j] for i, j in sel_edges)
                eq = prod(lam**(coupling*(tau[i] != tau[j])) for i, j in sel_edges)
                pin = prod(lam**((1-tau[i])*word[i]) for i in range(n))
                rewards = prod((1+lam**(1-s))/2 for s in tau)
                assert local*eq*pin*rewards == t**(boundary-missed)*lam**(coupling*cut+p)*(
                    (1+lam)/2)**len(inactive)
                assert missed <= len(inactive)
                count += 1
    return count


class OneEdge:
    """Two antialigned raw sites, four Margulis selectors, one shifted probe spacer."""

    lam = F(15*A+3, 15*A+5)
    t = 2*lam/(1+lam**2)
    rho = F(W+2, W-1)
    kappa = F(3, W-1)

    def __init__(self):
        self.sel_edges = mgg_edges(2)
        self.blocks = [('pin', (0, 2)), ('pin', (1, 3)), ('work', (0, 1, 4, 5))]
        self.blocks.extend(('reward', (2+i,)) for i in range(4))
        self.blocks.extend(('eq', (2+i, 2+j)) for i, j in self.sel_edges)
        self.blocks.append(('probe', (2,)))
        self.neighbors = [set() for _ in range(6+len(self.blocks))]
        for j, (_, sites) in enumerate(self.blocks):
            group = {*sites, 6+j, 6+(j-1)%len(self.blocks)}
            for v in group:
                self.neighbors[v].update(group-{v})

    @staticmethod
    @lru_cache(maxsize=None)
    def block(kind, bits):
        if kind == 'pin':
            x, t = bits
            choices = [(t or not x,)]
        elif kind == 'work':
            x, y, s, t = bits
            choices = [packet(s, g, x, y)+packet(t, h, 1-x, 1-y)
                       for g, h in product(range(2), repeat=2)]
        elif kind == 'reward':
            t, = bits
            choices = [(t or not y,) for y in range(2)]
        elif kind == 'eq':
            s, t = bits
            choices = [(not s or t, not t or s)]
        else:
            assert kind == 'probe'
            choices = [bits]
        matrices = []
        for choice in choices:
            chain = []
            for j, bit in enumerate(choice):
                if j:
                    chain.append(bridge(1))
                chain.append(private(int(bit), probe=kind=='probe'))
            matrices.append(matrix_product(chain))
        return [[sum(m[i][j] for m in matrices) for j in range(3)] for i in range(3)]

    @lru_cache(maxsize=None)
    def mass(self, gauge, support, sum_cuts=False):
        # The first six support labels are raw and selector *defects* relative to this gauge.
        bits = tuple(b^int(i in support) for i, b in enumerate((*gauge, 1, 1, 1, 1)))
        chain = []
        for j, (kind, sites) in enumerate(self.blocks):
            table = self.block(kind, tuple(bits[i] for i in sites))
            demand = int(kind == 'probe')
            if sum_cuts:
                spacer = bridge(1, demand)
            elif 6+j in support:
                spacer = [[3*int((a-b-demand)%3 == 0) for b in range(3)] for a in range(3)]
            else:
                spacer = [[W-1]*3 for _ in range(3)]
            chain.append(mul(table, spacer))
        result = matrix_product(chain)
        return sum(result[i][i] for i in range(3))

    def parts(self, support):
        remaining = set(support)
        while remaining:
            part = {remaining.pop()}
            stack = list(part)
            while stack:
                new = self.neighbors[stack.pop()] & remaining
                stack.extend(new)
                part.update(new)
                remaining.difference_update(new)
            yield frozenset(part)


def full_controls():
    ring = OneEdge()
    gauges = ((0, 1), (1, 0))
    rng = Random(1906)
    charts = [[0, 0] for _ in range(4)]
    references = []
    separated = 0
    mass_checks = 0
    for g, gauge in enumerate(gauges):
        reference = ring.mass(gauge, frozenset())
        references.append(reference)
        for word in product(range(2), repeat=6):
            x, tau = word[:2], word[2:]
            d = {i for i in range(2) if x[i] != gauge[i]}
            s = {2+i for i in range(4) if not tau[i]}
            support = frozenset(d | s)
            boundary = int(x[0] == x[1])
            selector_cut = sum(tau[i] != tau[j] for i, j in ring.sel_edges)
            missed = int(bool(boundary) and not tau[2+x[0]])
            p = sum(x[i] for i in range(2) if not tau[i])
            ratio = (ring.t**(boundary-missed)*ring.lam**(selector_cut+p)
                     *((1+ring.lam)/2)**len(s))
            # For these short packets there are nine internal work spacers and
            # one per selector equality. Equalities change only at cut edges.
            changed_internal = (9 if d or s.intersection((4, 5)) else 0)+selector_cut
            relative = F(ring.mass(gauge, support), reference)
            assert ratio/ring.rho**changed_internal <= relative <= ratio*ring.rho**changed_internal
            # Tie conventions: selector ties passive, raw ties to the gauge matching x[0].
            if len(d) < 1 or (len(d) == 1 and x[0] == gauge[0]):
                charts[x[0]+2*x[1]][int(len(s) < 2)] += ring.mass(gauge, support, True)
            mass_checks += 1
        for _ in range(120):
            support = frozenset(rng.sample(range(len(ring.neighbors)), rng.randrange(1, 9)))
            parts = list(ring.parts(support))
            separated += int(len(parts) > 1)
            lhs = F(ring.mass(gauge, support), reference)
            assert lhs == prod(F(ring.mass(gauge, c), reference) for c in parts)
            cuts = {v for v in support if v >= 6}
            assert lhs <= ring.kappa**len(cuts)*F(ring.mass(gauge, support-cuts), reference)
    assert references[0] != references[1] and separated > 0
    independent, words = tiny_ring()
    assert charts == independent
    return mass_checks, separated, words


if __name__ == "__main__":
    # Original inequalities give t <= 2^-95, h_x > 9/20 and rho^(10a) <= 2.
    r = F(1, 128*W)
    assert F(2**(9*20), 2**(95*9)) < r**20
    assert 48**2*r < 1
    count = isolated_double()
    mass_checks, parts, words = full_controls()
    print(f"Degree-nine side-two double: {count} isolated activity identities across both gauges "
          "and slot assignments.")
    print(f"Literal one-edge rings: {mass_checks} raw/selector comparisons, 240 cut bounds, "
          f"{parts} separated supports, unequal gauge references; both majority masses agree "
          f"with {words} direct Boolean completions.")
