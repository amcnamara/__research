"""Smaller token pools for the signed tension construction.
The ternaries and module substitutions are explicit. The full tensor matrix remains analytic.
"""
from itertools import combinations, product
from random import Random

from numbered_charge_projections_from_graph_tensions import Tension, generators
from crossed_charge_graphs_with_separate_token_pools import bit, shift_name
from shared_demand_sites_in_two_cubic_charge_graphs import FrozenForest, holds


class SmallTension(Tension):
    """Use 15 tokens on each side, retaining the original signed torus solver."""

    def __init__(self, edges, partial, sign, seed):
        assert edges and all(a < b for a, b in edges) and len(edges) == len(set(edges))
        self.edges, self.partial, self.sign, self.broken = edges, partial, sign, False
        self.count = 1+2*len(edges) if partial else len(edges)
        self.n = 30*self.count+13
        self.last = self.n+6
        self.header = [tuple(-(i+3) if b else i+3 for i, b in enumerate(pattern))
                       for pattern in product(range(2), repeat=3) if any(pattern)]
        self.header += [(-1, 2, 3), (1, -2, 3), (self.last if sign else -self.last, 3, 4)]
        self.ids = tuple(range(11, 2*self.last-1, 2))
        rng = Random(seed)
        self.mask = [(i+6)*rng.choice((-1, 1)) for i in range(self.n)]
        order = rng.sample(range(self.n), self.n)
        self.pools = [tuple(order[:43])] + [tuple(order[i:i+30]) for i in range(43, self.n, 30)]
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.start = self.last+1
        self.packets = []
        for q, row in generators(edges, partial):
            slots = []
            for k, c in row.items():
                block = [self.mask[j] for j in self.pools[k]]
                if k == 0:
                    block.extend((1, self.last))
                assert len(block) % 15 == 0
                slots.extend([x if c > 0 else -x for x in block]*abs(c))
            carry = []
            for i in range(0, len(slots), 40):
                links = list(range(self.start, self.start+q)) if i+40 < len(slots) else []
                self.start += len(links)
                part = carry+slots[i:i+40]+links
                assert 2 <= len(part) <= 50
                self.packets.append((q, part, links))
                carry = [-v for v in links]

    def honest(self):
        x = [0]*self.n
        for j, pool in enumerate(self.pools):
            for i in pool[:15+13*int(j == 0)*self.sign]:
                x[i] = 1
        return tuple(x)

    def banks(self, pool, side, start, truth):
        # Evaluate a concrete satisfying pair of injections.
        for sense in (side, 1-side):
            targets = [self.mask[i]*(2*sense-1) for i in pool]
            available = [k for k, name in enumerate(targets) if bit(truth, name)]
            assert len(available) >= 15
            by_dest = [[] for _ in targets]
            for d in available[:15]:
                names = tuple(range(start, start+len(pool)))
                start += len(pool)
                for k, name in enumerate(names):
                    by_dest[k].append(name)
                    truth[name] = int(k == d)
                    yield -name, targets[k], 3
                x = names[0]
                for k, y in enumerate(names[1:-1], 1):
                    z = start
                    start += 1
                    truth[z] = int(d <= k)
                    yield x, y, -z
                    yield -x, z, 3
                    yield -y, z, 3
                    yield -x, -y, 3
                    x = z
                yield x, names[-1], 3
                yield -x, -names[-1], 3
            for names in by_dest:
                for i, j in combinations(names, 2):
                    yield -i, -j, 3

    def score(self, mark, x, dummy=0):
        ctrl = self.controls(mark, x, dummy)
        assert all(holds(row, ctrl) for row in self.header)
        total = len(self.header)
        for q, p, raw, names, private, start in self.modules():
            local = {i: bit(ctrl, names[i]) for i in p.source}
            flow, error = FrozenForest(p).complete(p, q, local)
            assert error == 0
            word = dict(local)
            for v, es in p.inc.items():
                view = p.view(q, v, local.get(p.pin.get(v), 0), (flow[e] for e in es))
                for j, b in view.items():
                    assert word.setdefault(j, b) == b
            for j in private:
                ctrl[names[j]] = word[j]
            for row in raw:
                numbered = tuple(shift_name(names, a) for a in row)
                assert len(set(map(abs, numbered))) == 3 and holds(numbered, ctrl)
            total += len(raw)
        for pool, side in zip(self.pools, self.swaps, strict=True):
            for row in self.banks(pool, side, start, ctrl):
                assert len(set(map(abs, row))) == 3 and holds(row, ctrl)
                total += 1
            start += 30*(2*len(pool)-2)
        assert set(ctrl) == set(range(1, start))
        return len(ctrl), total, 2*len(ctrl)+7*total
