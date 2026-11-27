"""Count actual Hamiltonian edge sets and test adaptive one-edge extraction."""

from collections import Counter
from itertools import combinations, product


class Graph:
    """Edge numbers survive vertex substitutions, including on adjacent sites."""

    def __init__(self, n, endpoints):
        self.next_site = n
        self.endpoints = list(endpoints)

    def sites(self, count):
        first = self.next_site
        self.next_site += count
        return list(range(first, self.next_site))

    def incident(self, site):
        return [e for e, ends in enumerate(self.endpoints) if site in ends]

    def redirect(self, eid, old, new):
        u, v = self.endpoints[eid]
        assert old in (u, v)
        self.endpoints[eid] = (new, v) if u == old else (u, new)

    def add(self, u, v):
        self.endpoints.append((u, v))
        return len(self.endpoints) - 1

    def prism(self, site, rung):
        other = [eid for eid in self.incident(site) if eid != rung]
        assert len(other) == 2
        upper = [None] + self.sites(4)
        lower = self.sites(5)
        for eid, new in zip([rung, *other], [lower[0], upper[1], upper[4]]):
            self.redirect(eid, site, new)
        for j in range(1, 5):
            self.add(upper[j], lower[j])
        for rim in (upper, lower):
            for j in range(5):
                a, b = rim[j], rim[(j + 1) % 5]
                if a is not None and b is not None:
                    self.add(a, b)

    def copies(self, site, leg, depth):
        opposite = []
        for _ in range(depth):
            other = [eid for eid in self.incident(site) if eid != leg]
            fresh, left, right = self.sites(3)
            for eid, end in zip([leg, *other], [fresh, left, right]):
                self.redirect(eid, site, end)
            self.add(fresh, left)
            self.add(fresh, right)
            opposite.append((left, self.add(left, right)))
            site = fresh
        return opposite

    def amplifier(self, site, rung, depth):
        for endpoint, copy in self.copies(site, rung, depth):
            self.prism(endpoint, copy)

    def expand(self, lists, depth):
        for v, allowed in enumerate(lists):
            ports = self.incident(v)
            tri = self.sites(3)
            for eid, site in zip(ports, tri):
                self.redirect(eid, v, site)
            for i in range(3):
                self.add(tri[i], tri[(i + 1) % 3])
            for eid, site in zip(ports, tri):
                if eid in allowed:
                    self.amplifier(site, eid, depth)

    def cycles(self):
        vertices = sorted({v for ends in self.endpoints for v in ends})
        adj = {v: [] for v in vertices}
        assert len({tuple(sorted(e)) for e in self.endpoints}) == len(self.endpoints)
        for eid, (u, v) in enumerate(self.endpoints):
            adj[u].append((v, eid))
            adj[v].append((u, eid))
        assert all(len(es) == 3 for es in adj.values())
        all_edges = frozenset(range(len(self.endpoints)))

        def choose(unmatched, matching):
            if unmatched:
                u = min(unmatched, key=lambda s: sum(v in unmatched for v, _ in adj[s]))
                for v, eid in adj[u]:
                    if v in unmatched:
                        yield from choose(unmatched - {u, v}, matching | {eid})
            else:
                reached = {vertices[0]}
                pending = list(reached)
                while pending:
                    for v, eid in adj[pending.pop()]:
                        if eid not in matching and v not in reached:
                            reached.add(v)
                            pending.append(v)
                if len(reached) == len(vertices):
                    yield all_edges - matching

        yield from choose(set(vertices), set())


K4 = list(combinations(range(4), 2))


def verify_physical_counts():
    old = Graph(4, K4)
    originals = list(old.cycles())
    assert len(originals) == 3
    old_ids = frozenset(range(6))
    for depth in range(3):
        g = Graph(4, K4)
        g.amplifier(0, old.incident(0)[0], depth)
        counts = Counter(h & old_ids for h in g.cycles())
        for h in originals:
            expected = 3**depth if 0 not in h else 1
            assert counts[h] == expected
        assert set(counts) == set(originals)
    cases = 0
    for selected in ([], [0], [1, 2], [0, 1, 2]):
        lists = [set(selected), set(), set(), set()]
        if len(selected) < 2:
            lists[1] = {0}
        g = Graph(4, K4)
        g.expand(lists, 1)
        actual = Counter(h & old_ids for h in g.cycles())
        expected = {h: 3**sum(bool(a - h) for a in lists) for h in originals}
        assert actual == expected
        cases += 1
    g = Graph(4, K4)
    copies = [eid for _, eid in g.copies(0, 0, 8)]
    physical = list(g.cycles())
    assert len(physical) == len(originals)
    for h in physical:
        assert all((eid in h) == (0 in h) for eid in copies)
    assert all(len(h ^ other) >= 9 for h in physical for other in physical
               if (0 in h) != (0 in other))
    return cases


def verify_adaptive_extraction():
    edges = [(i + 5*j, (i + 1) % 5 + 5*j) for j in range(2) for i in range(5)]
    edges += [(i, i + 5) for i in range(5)]
    old = Graph(10, edges)
    cycles = list(old.cycles())
    assert len(cycles) == 5
    penalty = 3**8
    # A known cycle is supplied independently of the pins. At an intermediate
    # probability, branch on BOTH possible replies to the promise problem.
    nodes = 0
    for needle, other in product(range(len(edges)), repeat=2):
        domains = [set(old.incident(v)) for v in range(10)]
        for eid in (needle, other):
            domains[edges[eid][0]].discard(eid)
        yes = any({needle, other} <= h for h in cycles)

        def visit(eid, lists, bits):
            nonlocal nodes
            nodes += 1
            if eid == len(edges):
                assert (bits in cycles and {needle, other} <= bits) == yes
                return
            scores = {h: penalty**sum(bool(a - h) for a in lists) for h in cycles}
            used = sum(w for h, w in scores.items() if eid in h)
            total = sum(scores.values())
            # 1/100 is a convenient finite-instance promise threshold.
            options = [True] if 100 * used >= 99 * total else (
                [False] if 100 * used <= total else [False, True]
            )
            u = edges[eid][0]
            for present in options:
                new = list(lists)
                new[u] = lists[u] - {eid} if present else lists[u] & {eid}
                visit(eid + 1, new, bits | {eid} if present else bits)

        visit(0, domains, frozenset())
    return nodes


def verify_switch_and_parallel_queries():
    for a, b, c, t in product((False, True), repeat=4):
        witnesses = [private for private in (False, True)
                     if (not t or a or private) and (not private or b or c)]
        assert bool(witnesses) == (not t or a or b or c)
        if not t:
            assert False in witnesses
    # Over every pin list on K4, test the AND of separately tilted queries.
    g = Graph(4, K4)
    cycles = list(g.cycles())
    multiplier = 3**12
    for mask in range(1, 1 << len(K4)):
        pins = {i for i in range(len(K4)) if mask & (1 << i)}
        weights = {h: multiplier**(2 * len(h & pins)) for h in cycles}
        used = [sum(w for h, w in weights.items() if eid in h) for eid in pins]
        missed = [multiplier * (sum(weights.values()) - w) for w in used]
        if any(pins <= h for h in cycles):
            assert all(w > 100 * bad for w, bad in zip(used, missed))
        else:
            assert any(bad > 100 * w for w, bad in zip(used, missed))
    # Integer comparisons for the N/10 probability gap and N/20 count gap.
    assert 3**40 > 2**56


if __name__ == "__main__":
    verify_switch_and_parallel_queries()
    cases = verify_physical_counts()
    nodes = verify_adaptive_extraction()
    print(f"Three amplifier depths, {cases} physical turn lists, 225 pin pairs, {nodes} query prefixes passed")
