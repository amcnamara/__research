"""Exact source covariances after summing the isolated equality-cycle selectors."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from sampler_local_views import mgg_edges


BITS = (0, 1)


def covariance(values):
    """Covariance of two binary bits from four unnormalized weights in 00,01,10,11 order."""
    a, b, c, d = values
    return F(a*d-b*c, sum(values)**2)


class SelectorPartition:
    """Build a variable elimination schedule once; changing source words changes only the fields."""

    def __init__(self, n, selector_count, edges, lam, coupling):
        assert selector_count >= 3*n
        self.n = n
        self.size = selector_count
        self.lam = lam
        self.t = 2*lam/(1+lam*lam)
        self.edge_weights = Counter(tuple(sorted(edge)) for edge in edges)
        self.edge_tables = []
        self.coupling = coupling
        a, b = lam.numerator, lam.denominator
        for m in self.edge_weights.values():
            cut, aligned = a**(coupling*m), b**(coupling*m)
            self.edge_tables.append((aligned, cut, cut, aligned))
        live = {i: (i,) for i in range(selector_count)}
        live.update({selector_count+i: pair for i, pair in enumerate(self.edge_weights)})
        self.steps = []
        ids = set(range(selector_count))
        next_id = len(live)
        self.width = 0
        while ids:
            adj = {v: set() for v in ids}
            for scope in live.values():
                for v in scope:
                    adj[v].update(scope)
                    adj[v].discard(v)
            def priority(v):
                fill = sum(len(adj[v]-adj[w]-{w}) for w in adj[v])
                return fill, len(adj[v]), v
            v = min(ids, key=priority)
            ids.remove(v)
            boundary = sorted(adj[v])
            self.width = max(self.width, len(boundary))
            full = [v, *boundary]
            args = []
            for key, scope in list(live.items()):
                if v not in scope:
                    continue
                del live[key]
                positions = [full.index(j) for j in scope]
                # Embed each incoming factor in the common assignment table.
                indices = [sum(((mask >> b) & 1) << i for i, b in enumerate(positions))
                           for mask in range(1 << len(full))]
                args.append((key, indices))
            self.steps.append((1 << len(full), args))
            live[next_id] = tuple(boundary)
            next_id += 1
        assert list(live.values()) == [()]

    def slots(self, edge, flips):
        # First slot violates 10 and the other violates 01 before an orientation swap.
        base = self.n+2*edge
        return base+flips[edge], base+1-flips[edge]

    def fields(self, source, flips):
        a, b = self.lam.numerator, self.lam.denominator
        u, v = self.t.numerator, self.t.denominator
        # Scale each factor by a constant common to all selector and source words.
        fields = [[a+b, 2*b] for _ in range(self.size)]
        for i, bit in enumerate(source):
            fields[i][0] *= a if bit else b
            fields[i][1] *= b
            nxt = source[(i+1)%self.n]
            for slot, violated in zip(self.slots(i, flips), (bit > nxt, bit < nxt)):
                fields[slot][0] *= v
                fields[slot][1] *= u if violated else v
        return fields

    def partition(self, source, flips, pins=()):
        fields = self.fields(source, flips)
        for i, val in pins:
            fields[i][1-val] = 0
        factors = [*fields, *self.edge_tables]
        for size, inputs in self.steps:
            table = [1]*size
            for key, indices in inputs:
                arg = factors[key]
                table = [w*arg[j] for w, j in zip(table, indices)]
            factors.append([table[i]+table[i+1] for i in range(0, size, 2)])
        return factors[-1][0]

    def direct(self, source, flips, state):
        # Independent form before denominator clearing, retaining only the source-dependent factors.
        tau = [state >> j & 1 for j in range(self.size)]
        cut = sum(m for (a, b), m in self.edge_weights.items() if tau[a] != tau[b])
        reward = 2**sum(tau)*(1+self.lam)**(self.size-sum(tau))
        pin = sum(source[i]*(1-tau[i]) for i in range(self.n))
        active_walls = 0
        for i, bit in enumerate(source):
            nxt = source[(i+1)%self.n]
            if bit != nxt:
                slot = self.slots(i, flips)[int(bit < nxt)]
                active_walls += tau[slot]
        return reward*self.lam**(self.coupling*cut+pin)*self.t**active_walls


def source_control():
    n = 8
    edges = mgg_edges(5)
    model = SelectorPartition(n, 25, edges, F(1, 2), 1)
    # Permuting the selector graph against fixed slot indices is equivalent
    # to permuting all pin and gate allocations against the same native graph.
    new_id = [(7*j+3)%25 for j in range(25)]
    moved = SelectorPartition(n, 25, [(new_id[i], new_id[j]) for i, j in edges], F(1, 2), 1)
    centers = (0, 3, 5)
    assert min(min(j-i, n-j+i) for i, j in combinations(centers, 2)) >= 2
    layouts = [(model, (0,)*n), (model, (0,1,0,1,1,0,1,0)), (model, (1,)*n),
               (moved, (0,1,0,1,1,0,1,0))]
    all_tables = []
    for model, flips in layouts:
        weights = {}
        states = {}
        for bits in product(BITS, repeat=3):
            source = [1]*n
            for i, value in zip(centers, bits):
                source[i] = value
            states[bits] = source
            weights[bits] = model.partition(source, flips)
        covs, costs = [], []
        for other in (0, 1, None):
            private = BITS if other is None else (other,)
            pair = [sum(weights[i, j, b] for b in private) for i, j in product(BITS, repeat=2)]
            cov = covariance(pair)
            assert cov > 0
            norm = sum(pair)
            px = F(pair[2]+pair[3], norm)
            py = F(pair[1]+pair[3], norm)
            calibrated = [a*b for a, b in product((1-px, px), (1-py, py))]
            moment = sum(F(z, norm)**2/q for z, q in zip(pair, calibrated))
            assert moment == 1+cov**2/(px*(1-px)*py*(1-py)) > 1
            # Under the 00-base target the flip rates R_i,R_j factor pointwise.
            # Their covariance is the source odds determinant divided by Z00 squared.
            base = sum(weights[0, 0, z] for z in private)
            odds_cov = F(pair[3], base)-F(pair[2]*pair[1], base**2)
            assert odds_cov == F(norm**2, base**2)*cov
            pins = [sum(model.partition(states[0, 0, b], flips, ((centers[0], i), (centers[1], j)))
                        for b in private) for i, j in product(BITS, repeat=2)]
            pin_cov = covariance(pins)
            assert sum(pins) == base and odds_cov >= (1-model.lam)**2*pin_cov > 0
            covs.append(cov)
            costs.append(moment)
        all_tables.append(tuple(F(w, sum(weights.values())) for w in weights.values()))
        label = "permuted" if model is moved else "standard"
        print(f"{label} allocation, layout {''.join(map(str, flips))}, "
              f"source covariances (third=0,1,free) "
              f"{', '.join(f'{float(x):.9f}' for x in covs)}, calibrated-product C "
              f"on the free pair {float(costs[-1]):.10f}.")
    assert len(set(all_tables)) == len(layouts)
    print(f"Eight source spins, 25 Margulis selectors, elimination "
          f"widths {sorted({instance.width for instance, _ in layouts})}.")


def direct_control():
    n = 3
    model = SelectorPartition(n, 9, mgg_edges(3), F(2, 3), 2)
    flips = (0, 1, 0)
    zero = (0,)*n
    direct_zero = sum(model.direct(zero, flips, state) for state in range(1 << model.size))
    relative_scale = F(model.partition(zero, flips), direct_zero)
    for source in product(BITS, repeat=n):
        total = sum(model.direct(source, flips, state) for state in range(1 << model.size))
        assert model.partition(source, flips) == relative_scale*total
    # Both neighboring bits equal one. Read the local source flip odds against
    # the original unsummed selector weights for every selector state.
    lo, hi = (0,1,1), (1,1,1)
    left, _ = model.slots(2, flips)
    _, right = model.slots(0, flips)
    for state in range(1 << model.size):
        exponent = (state >> left & 1)+(state >> right & 1)
        ratio = model.lam**(1-(state&1))/model.t**exponent
        assert model.direct(hi, flips, state) == ratio*model.direct(lo, flips, state)
    print("Three-site independent summation: eight source partitions and 512 local flip ratios.")


def pinned_chain():
    # Four path sites with unequal couplings and two arbitrarily pinned external
    # neighbors at each site. Enumerate all 256 boundary words and all internal words.
    q = F(2, 3)
    interactions = [1, 2, 1]
    original = [(F(3, 5), 1), (1, F(5, 3)), (F(2, 3), 1), (1, F(4, 5))]
    det_floor = q**8*prod(a*b for a, b in original)*prod(1-q**(2*m) for m in interactions)
    uniform_cov_bound = det_floor/(16*prod(max(f) for f in original))**2
    least = 1
    for exterior in product(BITS, repeat=8):
        fields = [[original[i][bit]*q**sum(bit != x for x in exterior[2*i:2*i+2])
                   for bit in BITS] for i in range(4)]
        ends = dict.fromkeys(product(BITS, repeat=2), 0)
        for word in product(BITS, repeat=4):
            cuts = sum(m*(word[i] != word[i+1]) for i, m in enumerate(interactions))
            ends[word[0], word[-1]] += prod(f[x] for f, x in zip(fields, word))*q**cuts
        determinant = ends[0, 0]*ends[1, 1]-ends[1, 0]*ends[0, 1]
        expected = prod(a*b for a, b in fields)*prod(1-q**(2*m) for m in interactions)
        assert determinant == expected == det_floor > 0
        least = min(least, determinant/sum(ends.values())**2)
    assert least >= uniform_cov_bound > 0
    print(f"Pinned selector chain: 256 external words, minimum endpoint covariance {float(least):.9f}, "
          f"uniform lower bound {float(uniform_cov_bound):.9f}.")


if __name__ == "__main__":
    direct_control()
    pinned_chain()
    source_control()
