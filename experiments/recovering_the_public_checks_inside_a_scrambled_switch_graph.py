"""Read the record predicates before filtering the public switch graph.

Python 3, NetworkX, and the dependencies of the two original printers.
No solver is needed to recognize the unary pairs, clauses and parity chains.
The final sweeps compare against the graph and the old answers exhaustively.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx

from correcting_unknown_triples_before_the_forced_sign import canon, parity
from crossing_the_public_switches_under_fresh_clause_checks import unpack
from lifting_a_public_hash_to_four_site_switches import Lift, graph, tables


def values(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x-1) & mask


def literals(m, x):
    return tuple((1 << j, x >> j & 1)
                 for j in range(m.bit_length()) if m >> j & 1)


class Reader:
    """All table entries are public systems of binary affine tests.

    Variable order and the direction of each bit may change. No information
    about old empty tables can be inferred. A vertex is an integer ring ID.
    """
    def __init__(self, g):
        self.tables = []
        self.unary = []
        self.clauses = []
        self.equations = []
        raw = nx.Graph()
        for u, v in g.edges:
            if not (g[u].keys() & g[v].keys()):
                raw.add_edge(u, v)
        sides = []
        for block in sorted(nx.connected_components(raw), key=min):
            lo = min(block)
            right = set(raw[lo])
            left = block-right
            assert right and left
            assert all(set(raw[x]) == right for x in left)
            sides.append((left, right))
        self.n = len(sides)
        # The unaries come first, bit j represented by entry unary[j][0 or 1].
        pins = []
        for j, (left, right) in enumerate(sides):
            bit = 1 << j
            p = (min(left), min(right))
            self.unary.append(p)
            self.tables.append({v: ((bit, a),) for a, v in enumerate(p)})
            for a, group in enumerate((left, right)):
                for v in sorted(group-{p[a]}):
                    pins.append({v: ((bit, a),)})
                    self.equations.append((bit, a))
        self.tables.extend(pins)
        obs = {}
        buckets = defaultdict(lambda: defaultdict(list))
        for v in sorted(set(g)-set(raw)):
            m = x = 0
            for j, pair in enumerate(sides):
                hits = [a for a, group in enumerate(pair) if group & g[v].keys()]
                if hits:
                    a, = hits
                    assert pair[a] <= g[v].keys()
                    m |= 1 << j
                    x |= (1-a) << j
            if m.bit_count() == 3:
                buckets[m][x].append(v)
            else:
                assert m.bit_count() <= 2
                obs[v] = m, x
        # On a triple, multiplicity of an assignment counts the old clauses
        # it satisfies. Redistribute interchangeable vertices among the tables.
        for m, groups in buckets.items():
            count, rem = divmod(sum(map(len, groups.values())), 7)
            assert not rem
            forbidden = [z for z in values(m) for _ in range(count-len(groups[z]))]
            assert len(forbidden) == count
            for z in forbidden:
                self.clauses.append((m, z))
                self.tables.append({groups[x].pop(): literals(m, x)
                                    for x in values(m) if x != z})
        # Delete conflicts through the primary bits. Each longer path has one
        # end pin and four records at every gate. Different paths are disjoint.
        h = nx.Graph()
        h.add_nodes_from(obs)
        for u, v in g.subgraph(obs).edges:
            a, p = obs[u]
            b, q = obs[v]
            if not (a & b & (p ^ q)):
                h.add_edge(u, v)
        detached = defaultdict(list)
        short = []
        for block in nx.connected_components(h):
            if len(block) == 1:
                v, = block
                m, x = obs[v]
                if not m:
                    self.tables.append({v: ()})  # passing constant
                else:
                    assert m.bit_count() == 2
                    detached[m, x].append(v)
                continue
            pin, = [v for v in block if not obs[v][0]]
            if len(block) == 3:
                pair = block-{pin}
                m, = {obs[v][0] for v in pair}
                a, = {parity(obs[v][1]) for v in pair}
                assert m.bit_count() == 2
                short.append((m, a ^ 1, pin, pair))
                continue
            first = [v for v in block if obs[v][0].bit_count() == 2]
            assert len(first) == 4
            by_bit = defaultdict(list)
            for v in block-{pin}-set(first):
                by_bit[obs[v][0]].append(v)
            m, = {obs[v][0] for v in first}
            out = {v: parity(obs[v][1]) for v in first}
            self.tables.append({v: literals(*obs[v]) for v in first})
            while by_bit:
                (b, gate), = [(b, gate) for b, gate in by_bit.items()
                              if any(u in h[v] for u in out for v in gate)]
                assert not (m & b) and b.bit_count() == 1 and len(gate) == 4
                tests, new = {}, {}
                for v in gate:
                    a, = {out[u] ^ 1 for u in out if u in h[v]}
                    tests[v] = ((m, a), (b, int(bool(obs[v][1]))))
                    new[v] = a ^ int(bool(obs[v][1]))
                self.tables.append(tests)
                out = new
                m |= b
                del by_bit[b]
            a, = {out[v] ^ 1 for v in out if v in h[pin]}
            self.equations.append((m, a))
            self.tables.append({pin: ((m, a),)})
        for m, a, pin, pair in short:
            rest = [detached[m, x].pop() for x in values(m) if parity(x) == a]
            self.tables.append({v: literals(*obs[v]) for v in [*pair, *rest]})
            self.tables.append({pin: ((m, a),)})
            self.equations.append((m, a))
        assert not any(detached.values())
        assert Counter(v for tab in self.tables for v in tab) == Counter(list(g))

    def accepts(self, x):
        return (all(x & m != z for m, z in self.clauses)
                and all(parity(x & m) == a for m, a in self.equations))

    def read(self, x):
        return {v for tab in self.tables for v, tests in tab.items()
                if all(parity(x & m) == a for m, a in tests)}


def public_graph(tabs, rng):
    rec, edges = graph(tabs)
    n = len(rec)
    ids = list(range(n))
    rng.shuffle(ids)
    g = nx.Graph()
    g.add_nodes_from(ids)
    g.add_edges_from((ids[u], ids[v]) for u, v in edges)
    return g, dict(zip(ids, rec))


def reference(tabs, x):
    # Use literal original bit numbering, including the initial constant.
    sol, chosen = (x << 1) | 1, set()
    pos = 0
    for tab in tabs:
        if not tab:
            raise ValueError("an empty table is invisible")
        # Infer fresh outputs in passing order by the variable frontier.
        for j, (m, z) in enumerate(tab):
            if m.bit_count() == 3 and len(tab) == 4:
                out = 1 << (m.bit_length()-1)
                if not ((z ^ sol) & (m ^ out)):
                    sol |= z & out
            if not ((z ^ sol) & m):
                chosen.add(pos+j)
        pos += len(tab)
    return chosen


def sweep():
    rng = Random(510520)
    count = ok = dead = rows = copies = 0
    for n in range(3, 9):
        for i in range(40):
            z = rng.randrange(1 << n)
            src = []
            for _ in range(n):
                c = [j * rng.choice((1, -1)) for j in rng.sample(range(1, n+1), 3)]
                if i % 2 == 0 and not any((z >> (abs(j)-1) & 1) == (j > 0) for j in c):
                    c[0] *= -1
                if tuple(c) not in src:
                    src.append(tuple(c))
            tests = []
            for _ in range(n):
                p = rng.randrange(1 << n)
                a = (rng.getrandbits(1) if i % 2 and p else parity(p & z))
                tests.append(2*p + a)
            if n >= 5:
                # Passing constant and repeated short and long rows.
                tests = [0, 6+parity(3 & z), 6+parity(3 & z), 14+parity(7 & z),
                         14+parity(7 & z), *tests][:n]
            tabs = tables(n, src, tests)
            g, rec = public_graph(tabs, rng)
            reader = Reader(g)
            assert len(reader.tables) == len(tabs) and reader.n == n
            perm = []
            for a, b in reader.unary:
                _, m, t = rec[a]
                assert m.bit_count() == 1 and rec[b][1:] == (m, t ^ m)
                perm.append((m >> 1, t >> 1))
            assert sorted(m for m, _ in perm) == [1 << i for i in range(n)]
            counter = 0
            for x in range(1 << n):
                y = sum(int(x & m != a) << j for j, (m, a) in enumerate(perm))
                true = reference(tabs, x)
                status = len(true) == len(tabs)
                assert reader.accepts(y) == status
                count += 1
                if status:
                    selected = reader.read(y)
                    assert len(selected) == len(tabs)
                    assert g.subgraph(selected).number_of_edges() == 0
                    assert {list(rec)[i] for i in true} == selected
                    ok += 1
                    counter += 1
            dead += not counter
            rows += len(tests)
            copies += 1
    print("graphs, checks, trials, completions, dead", copies, rows, count, ok, dead)


def dense(n, target):
    # Primary variables 1,2 are pinned. Each clause contains both.
    assert n % 2 == 0 and n >= 4
    rows = [2, 5]
    for i in range(n):
        m = ((1 << n)-1) ^ (1 << i)
        rows.append((m << 3) | parity(m & target))
    return tables(n+2, [(1, 2, i+3) for i in range(n)], rows)


def solve(n, equations):
    pivots = {}
    for m, a in equations:
        while m:
            b = m & -m
            if b not in pivots:
                pivots[b] = m, a
                break
            u, d = pivots[b]
            m ^= u
            a ^= d
        assert m or not a
    assert len(pivots) == n
    x = 0
    for b in sorted(pivots, reverse=True):
        m, a = pivots[b]
        if parity(m & x) != a:
            x |= b
    return x


def scrambled():
    tabs = dense(4, 11)
    rec, edges = graph(tabs)
    lift = Lift(len(rec), edges)
    rng = Random(886534)
    perm = list(range(1, lift.n+1))
    rng.shuffle(perm)
    rows = {canon(perm[abs(x)-1]*(1 if x > 0 else -1) for x in c) for c in lift.rows}
    g, chart, _ = unpack(rows)
    reader = Reader(g)
    x = solve(reader.n, reader.equations)
    assert reader.accepts(x)
    mask = reader.read(x)
    assert len(mask) == len(tabs) and not g.subgraph(mask).number_of_edges()
    mode = chart(mask)
    groups = {v for v, b in mode.values()}
    assert len(groups) == lift.base+len(tabs)*lift.T
    truth = {v: rng.getrandbits(1) for v in sorted(groups)}
    word = {j: truth[a] ^ b for j, (a, b) in mode.items()}
    assert all(any(word[abs(x)] == (x > 0) for x in c) for c in rows)
    old = reference(tabs, (11 << 2) + 2)
    active = {i for i, (a, *_) in enumerate(lift.ports) if word[perm[a-1]] != word[perm[a]]}
    assert active == old
    print("scrambled sites, clauses, width, tables, recovered word",
          len(mode), len(rows), len(groups), len(mask), x)


if __name__ == '__main__':
    sweep()
    scrambled()
