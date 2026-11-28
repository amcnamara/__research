"""Check exact opposed-pair survival using the literal incidence balls."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def pair_equations(row):
    return [(a, b, 1 ^ sa ^ sb) for (a, sa), (b, sb) in combinations(row, 2)]


class WiredSource:
    def __init__(self, k, length, seed):
        self.k, self.length = k, length
        self.hubs = 2*k+1
        self.sites = self.hubs
        self.rows, self.links, self.arms = [], [], []
        wire_rows = []
        for negated in range(3):
            for block in range(k):
                core = []
                for slot in range(3):
                    site = 2*block+slot
                    arm = []
                    for _ in range(length):
                        child, helper = self.sites, self.sites+1
                        self.sites += 2
                        self.links.append((site, child, helper))
                        arm.append((site, child))
                        wire_rows.append(((site, 0), (child, 1), (helper, 0)))
                        wire_rows.append(((site, 0), (child, 1), (helper, 1)))
                        site = child
                    self.arms.append(arm)
                    core.append((site, int(slot == negated)))
                self.rows.append(tuple(core))
        self.core = len(self.rows)
        self.rows.extend(wire_rows)
        rng = Random(seed)
        self.switch = [rng.randrange(2) for _ in range(self.sites)] if seed else [0]*self.sites
        self.rows = [tuple((v, n ^ self.switch[v]) for v, n in row) for row in self.rows]
        self.adj = defaultdict(list)
        for j, row in enumerate(self.rows):
            for v, _ in row:
                self.adj[v].append(self.sites+j)
                self.adj[self.sites+j].append(v)

    def ball(self, j):
        start = self.sites+j
        dist = {start: 0}
        queue = deque([start])
        while queue:
            current = queue.popleft()
            for neighbor in self.adj[current]:
                if neighbor not in dist:
                    dist[neighbor] = dist[current]+1
                    queue.append(neighbor)
        return dist

    def test(self, j, radius):
        dist = self.ball(j)
        eqs = []
        for i, (u, v, _) in enumerate(self.links):
            first = self.core+2*i
            assert dist[self.sites+first] == dist[self.sites+first+1]
            if dist[self.sites+first] <= radius:
                # Derive the forced parity from the two actual signed rows.
                (_, a), (_, b), _ = self.rows[first]
                eqs.append((u, v, 1 ^ a ^ b))
        future = [self.rows[i] for i in range(j+1, self.core)
                  if dist[self.sites+i] <= radius]
        return eqs, future


def feasible(equations, clauses):
    # Quotient parity components. Enumerate a common word on all remaining
    # clause variables, leaving free components outside those clauses alone.
    edges = defaultdict(list)
    for a, b, p in equations:
        edges[a].append((b, p))
        edges[b].append((a, p))
    rep, parity = {}, {}
    for start in edges:
        if start in rep:
            continue
        rep[start], parity[start] = start, 0
        stack = [start]
        while stack:
            site = stack.pop()
            for other, p in edges[site]:
                expected = p ^ parity[site]
                if other in rep:
                    if parity[other] != expected:
                        return False
                else:
                    rep[other], parity[other] = start, expected
                    stack.append(other)
    reduced = [[(rep.get(v, v), p ^ parity.get(v, 0)) for v, p in row] for row in clauses]
    free = sorted({v for row in reduced for v, _ in row})
    for values in product(range(2), repeat=len(free)):
        assignment = dict(zip(free, values))
        if all(len({assignment[v] ^ p for v, p in row}) > 1 for row in reduced):
            return True
    return False


def completion(source, radius):
    tests = [source.test(j, radius) for j in range(source.core)]
    # A full-scope satisfiability test independently prunes impossible prefixes.
    all_wires, _ = source.test(0, 2*(source.sites+len(source.rows)))
    checks = 0

    def visit(j, past):
        nonlocal checks
        if j == source.core:
            return Fraction(1)
        wires, future = tests[j]
        eligible = [eq for eq in pair_equations(source.rows[j])
                    if feasible(wires+past+[eq], future)]
        assert eligible
        mass = Fraction(0)
        for eq in eligible:
            checks += 1
            new = past+[eq]
            if feasible(all_wires+new, source.rows[j+1:source.core]):
                mass += visit(j+1, new)/len(eligible)
        return mass

    return visit(0, []), checks


def wire_control():
    count = 0
    for switch in product(range(2), repeat=3):
        rows = [((0, switch[0]), (1, 1 ^ switch[1]), (2, p ^ switch[2])) for p in range(2)]
        for e1, e2 in product(*map(pair_equations, rows)):
            valid = [x for x in product(range(2), repeat=3)
                     if all(x[a] ^ x[b] == p for a, b, p in [e1, e2])]
            if valid:
                assert {x[0] for x in valid} == {0, 1}
                assert all(x[0] ^ x[1] == switch[0] ^ switch[1] for x in valid)
            count += 1
    return count


def loss(source, word):
    return sum(len({word[v] ^ p for v, p in row}) == 1 for row in source.rows)


def repair_control(source):
    count = 0
    for choices in product(*(pair_equations(row) for row in source.rows[:source.core])):
        word = list(source.switch)
        for i in range(source.hubs):
            word[i] ^= (i+1) % 2
        for arm in source.arms:
            for a, b in arm:
                word[b] = word[a] ^ source.switch[a] ^ source.switch[b]
        edits = 0
        for a, b, parity in choices:
            if word[a] ^ word[b] != parity:
                word[a] ^= 1
                edits += 1
        assert all(word[a] ^ word[b] == p for a, b, p in choices)
        assert loss(source, word) == edits <= source.core
        count += 1
    return count


def fair_control():
    source = WiredSource(1, 1, 91)
    helper = {w for _, _, w in source.links}
    sites = sorted(set(range(source.sites))-helper)
    wire_counts = Counter()
    passing = total = witnesses = 0
    for values in product(range(2), repeat=len(sites)):
        word = [0]*source.sites
        for v, value in zip(sites, values):
            word[v] = value
        failures = loss(source, word)
        core = sum(len({word[v]^p for v, p in row}) == 1 for row in source.rows[:source.core])
        wire_counts[failures-core] += 1
        passing += 8*failures < len(source.rows)  # ordinary gap 1/8
        witnesses += failures == 0
        total += 1
    assert witnesses == 2 and total == 2**12
    assert all(wire_counts[t] == 2**source.hubs*comb(len(source.links), t)
               for t in range(len(source.links)+1))
    return Fraction(passing, total), wire_counts


if __name__ == "__main__":
    cases = comparisons = repairs = 0
    for k, length, seed in product((1, 2), (1, 2, 3), (0, 175)):
        source = WiredSource(k, length, seed)
        for radius in (0, 4*length-1, 4*length, 4*length+1, 4*length+2, 8*length+5):
            value, calls = completion(source, radius)
            expected = (Fraction(8, 27) if radius < 4*length else
                        Fraction(5, 9) if radius < 4*length+2 else Fraction(1))
            assert value == expected**k, (k, length, radius, value)
            cases += 1
            comparisons += calls
        repairs += repair_control(source)
    fair, wire = fair_control()
    print("Radius/length/switch cases:", cases, "eligible continuations:", comparisons)
    print("Wire pair continuations:", wire_control(), "prefix repairs:", repairs)
    print("Fair passing probability at k=L=1:", fair, "wire losses 0 through", max(wire))
