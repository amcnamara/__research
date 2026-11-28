"""Literal cubic clause stars and deterministic counts using two generations of reads."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from counting_subcritical_binary_updates import CyclicBinaryUpdates


BITS = (0, 1)


def loss(rows, word):
    return sum(all(word[abs(lit)] != int(lit > 0) for lit in row) for row in rows)


@dataclass(frozen=True)
class Packet:
    kind: str
    kept: tuple
    hidden: tuple
    rows: tuple
    sign: int = 0

    def fiber_losses(self, boundary, pins):
        return [loss(self.rows, dict(zip(self.kept + self.hidden, boundary + hidden)))
                for hidden in product(BITS, repeat=len(self.hidden))
                if all(bit == pins.get(i, bit) for i, bit in zip(self.hidden, hidden))]

    def formula(self, t, boundary):
        if self.kind == 'incidence':
            x, y = boundary
            return 2 if x ^ y == self.sign else 1 + t
        if self.kind == 'field':
            return 4 if boundary[0] == 0 else 3 + t
        return 4*t if self.kind == 'no' else 3 + t

    def table(self, t, pins, literal):
        use_rows = literal or any(i in pins for i in self.hidden)
        return {bits: (sum(t**k for k in self.fiber_losses(bits, pins)) if use_rows
                       else self.formula(t, bits)) for bits in product(BITS, repeat=len(self.kept))}


class SignedClauseStars:
    """Print a native formula on a connected simple cubic graph with vertices 1..n."""

    def __init__(self, n, edges, signs, no_pad=False):
        self.n = n
        self.edges = tuple(edges)
        self.centers = tuple(range(1, n+1))
        self.kept = tuple(range(1, n+len(self.edges)+1))
        signs = tuple(signs)
        if len(signs) != len(self.edges) or any(len(s) != 2 or any(b not in BITS for b in s) for s in signs):
            raise ValueError('supply two incidence signs per edge')
        pairs = {tuple(sorted(e)) for e in self.edges}
        if not n or len(pairs) != len(self.edges) or any(u == v or u not in self.centers or v not in self.centers for u, v in self.edges):
            raise ValueError('expected a simple graph on 1..n')
        self.incident = {x: [] for x in self.centers}
        for e, (u, v) in enumerate(self.edges):
            self.incident[u].append((e, 0))
            self.incident[v].append((e, 1))
        if any(len(adj) != 3 for adj in self.incident.values()):
            raise ValueError('expected cubic graph')
        seen, todo = set(), [1]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(self.edges[e][1-side] for e, side in self.incident[x])
        if len(seen) != n:
            raise ValueError('expected connected graph')

        next_var = len(self.kept) + 1

        def fresh(count):
            nonlocal next_var
            variables = tuple(range(next_var, next_var + count))
            next_var += count
            return variables

        self.blocks = []
        for e, pair in enumerate(self.edges):
            y = self.n + e + 1
            block = []
            for x, flip in zip(pair, signs[e]):
                z, = fresh(1)
                signed_y = -y if flip else y
                rows = ((-x, signed_y, z), (x, -signed_y, z))
                block.append(Packet('incidence', (x, y), (z,), rows, flip))
            for _ in range(24):
                a, b = fresh(2)
                block.append(Packet('field', (y,), (a, b), ((-y, a, b),)))
            for _ in range(4):
                if no_pad:
                    a, b = fresh(2)
                    rows = tuple((sy*y, sa*a, sb*b) for sy, sa, sb in product((-1, 1), repeat=3))
                    block.append(Packet('no', (y,), (a, b), rows))
                else:
                    for _ in range(4):
                        a, b = fresh(2)
                        block.append(Packet('yes', (y,), (a, b), ((y, a, b), (-y, a, b))))
            self.blocks.append(tuple(block))
        self.variables = next_var - 1

    def tables(self, t, pins, literal=False):
        if not isinstance(t, (F, int)) or not 0 < t <= 1:
            raise ValueError('use an exact positive rational penalty at most one')
        if any(i not in range(1, self.variables+1) or b not in BITS for i, b in pins.items()):
            raise ValueError('pins must assign bits to printed variables')
        blocks = []
        for packets in self.blocks:
            left, right, *unary = (p.table(t, pins, literal) for p in packets)
            field = {y: prod(table[y,] for table in unary) for y in BITS}
            blocks.append((left, right, field))
        return blocks

    def compile(self, t, order, pins=None):
        """Fixed hidden pins modify their own tables. Recheck the read bound after pinning."""
        pins = {} if pins is None else pins
        if len(order) != len(self.kept) or set(order) != set(self.kept):
            raise ValueError('schedule must permute the retained printed variables')
        blocks = self.tables(t, pins)
        site = {x: j for j, x in enumerate(order)}
        neighbor_rows, probabilities = [], []
        for x in order:
            if x <= self.n:
                incident = self.incident[x]
                neighbors = tuple(self.n + e + 1 for e, side in incident)
            else:
                e = x - self.n - 1
                neighbors = self.edges[e]
                left, right, field = blocks[e]
                field_ratio = F(field[1], field[0])
            prob = []
            for index in range(1 << len(neighbors)):
                bits = tuple(index >> j & 1 for j in range(len(neighbors)))
                if x <= self.n:
                    weights = [prod(blocks[e][side][b, y] for (e, side), y in zip(incident, bits)) for b in BITS]
                else:
                    u, v = bits
                    weights = [left[u, b] * right[v, b] * field_ratio**b for b in BITS]
                prob.append(F(weights[1], sum(weights)))
            neighbor_rows.append(tuple(site[i] for i in neighbors))
            probabilities.append(prob)
        kernel = CyclicBinaryUpdates(neighbor_rows, probabilities, {site[x]: pins[x] for x in order if x in pins})

        def weight(bits):
            word = dict(zip(order, bits))
            return prod(left[word[u], word[y]] * right[word[v], word[y]] * field[word[y]]
                        for y, ((u, v), (left, right, field)) in
                        enumerate(zip(self.edges, blocks), self.n+1))

        return kernel, weight

    def literal_partition(self, t, pins):
        """Sum the original packet rows over private bits, mediators, then centers."""
        terms = []
        for y, ((u, v), (left, right, field)) in enumerate(zip(self.edges, self.tables(t, pins, True)), self.n+1):
            terms.append({(a, b): sum(left[a, bit] * right[b, bit] * field[bit] for bit in BITS
                                      if pins.get(y, bit) == bit) for a, b in product(BITS, repeat=2)})
        return sum(prod(table[bits[u-1], bits[v-1]] for (u, v), table in zip(self.edges, terms))
                   for bits in product(BITS, repeat=self.n)
                   if all(x > self.n or b == bits[x-1] for x, b in pins.items()))


def check_private(law, t, no_pad):
    fibers = values = 0
    for block in law.blocks:
        assert sum(len(p.rows) for p in block) == 60
        for p in block:
            for bits in product(BITS, repeat=len(p.kept)):
                losses = p.fiber_losses(bits, {})
                z = p.formula(t, bits)
                assert sum(t**k for k in losses) == z and min(losses) == int(p.kind == 'no')
                assert all(len(row) == 3 and len({abs(lit) for lit in row}) == 3 for row in p.rows)
                fibers += 1
                values += len(losses)
        assert sum(p.kind == 'no' for p in block) == (4 if no_pad else 0)
    # Score one full native word in two ways, including the literal auxiliary
    # probabilities conditional on the retained variables in each private fiber.
    word = {x: (x*x//3) % 2 for x in range(1, law.variables+1)}
    scored_hidden = []
    native_loss = 0
    for block in law.blocks:
        for p in block:
            bits = tuple(word[x] for x in p.kept)
            k = loss(p.rows, word)
            scored_hidden.append(F(t**k, p.formula(t, bits)))
            native_loss += k
    _, weight = law.compile(t, law.kept)
    assert weight(tuple(word[x] for x in law.kept)) * prod(scored_hidden) == t**native_loss
    return fibers, values


def check_counts(law, t):
    ratio = 2 / (1+t)
    theta = ((3+t)/4)**24
    all_unpinned = law.compile(t, law.kept)[0]
    means = all_unpinned.mean_reads
    assert all(v == 3*(ratio**3-1)/(ratio**3+1) > 2 for v in means[:law.n])
    assert all(v <= 8*theta for v in means[law.n:])
    a2 = [sum(a.mass * sum(means[j] for j in a.parents) for a in row) for row in all_unpinned.actions]
    assert max(a2) <= 24*theta < F(1, 20)
    order = (5, 1, 6, 2, 7, 3, 8, 4, 9, 10)
    # The optional private field pin is on the always-true value of its first
    # auxiliary bit. The field then loses one of its 24 bias factors.
    private = law.blocks[0][2].hidden[0]
    cases = [(law.kept, {}), (order, {2: 1, 8: 1, private: 1})]
    marginals = 0
    for schedule, pins in cases:
        kernel, weight = law.compile(t, schedule, pins)
        exact = law.literal_partition(t, pins)
        assert kernel.node_cap(F(1, 64)) > 0
        # Large original exponents make exact arithmetic at deep caps costly.
        # On this fixture the actual enclosures are already within ten percent.
        lo, hi = kernel.partition_interval(weight, F(1))
        assert 0 < lo <= exact <= hi <= F(11, 10)*lo
        # Inspect both a hub and a mediator at a shifted scan phase.
        for x in (1, 5):
            target = law.literal_partition(t, pins | {x: 1}) / exact
            a, b = kernel.approximate_marginal(schedule.index(x), F(1, 50), phase=-2)
            assert a <= target <= b <= a + F(1, 50)
            marginals += 1
    return len(cases), marginals


def main():
    edges = tuple(combinations(range(1, 5), 2))
    signs = ((1, 0), (0, 1), (1, 1), (0, 0), (1, 0), (0, 0))
    fibers = values = counts = marginals = 0
    for no_pad in (False, True):
        law = SignedClauseStars(4, edges, signs, no_pad)
        for t in (F(1, 16), F(1, 1 << 256)):
            f, v = check_private(law, t, no_pad)
            c, m = check_counts(law, t)
            fibers += f
            values += v
            counts += c
            marginals += m
    print(f'{fibers} original private fibers, {values} literal extensions, {counts} K4 partition intervals, '
          f'{marginals} native marginal intervals; 360 clauses and minima 0,24')


if __name__ == '__main__':
    main()
