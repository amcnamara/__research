"""A bounded-occurrence two-constant guard and its two-name reader.

The constructor is given a SAT instance. The reader uses only the signed
guard recovered from the physical measurements by the parent reader.
"""

from collections import Counter
from itertools import combinations
from math import prod

from counting_independent_moves_at_a_guarded_prism_deficit import (
    DeficitPair, bounded_coin, floor_root)
from counting_legal_moves_on_two_mixed_prism_constants import move_graphs
from pair_conflicts_on_new_primaries_at_a_guarded_prism_deficit import DeficitGuard
from two_directed_choices_at_a_six_regular_mixed_prism_guard import (
    literal_rows, satisfied)


def degree_six_bound(n, rows):
    """Lower bound using the paired exceptions, including possible overlap."""
    if (n < 3 or not rows or any(not 1 <= abs(x) <= n for c in rows for x in c)
            or max(Counter(abs(x) for c in rows for x in c).values()) > 6):
        raise ValueError("need occupied mixed triples with at most six uses")
    g = move_graphs(n, rows)
    u = sum(map(len, g))
    d = 2*n-len(rows)
    assert u >= d >= 0
    for j in (0, 1):
        for x, adj in g[j].items():
            assert len(adj) <= 5 or (len(adj) == 6 and g[1-j][x] == set())
    # If no site stays put at both constants the two families may overlap.
    separate = len(g[0].keys() | g[1].keys()) < n
    power = (2 if separate else 1)**12 * 7**u
    bound = 1+floor_root(power-1, 12)
    assert bound**12 >= (2 if n-d >= 5 else 1)**12 * 7**d
    return bound


class SixUsePair(DeficitPair):
    def __init__(self, rec):
        super().__init__(rec)
        self.earlier = self.bound
        self.bound = max(self.earlier, degree_six_bound(self.g.n, self.g.clauses))
        self.coin = bounded_coin(self.g.n, self.bound)


def pool_rows(rows, rail, count):
    """Pick disjoint target pairs first. Smaller controls may recycle targets."""
    disjoint, recycling = [], []
    used = set()
    for site in rail:
        x, y = rows[site]
        if x in used or y in used:
            recycling.append(site)
        else:
            disjoint.append(site)
            used.update((x, y))
    if len(disjoint) >= count:
        return disjoint[:count]
    if len(rail) < count:
        raise ValueError("not enough inactive rail heads")
    # In the small case maximize the number of newly freed pool sites locally.
    for _ in range(count-len(disjoint)):
        site = max(recycling, key=lambda v: len(set(rows[v])-used))
        used.update(rows[site])
        disjoint.append(site)
        recycling.remove(site)
    return disjoint


class BothRails:
    """Prescribe the two conflict graphs, preserving all old solution projections.

    Each entry of graphs is (size, unsigned edges in local 0-based names).
    Graph b describes flips starting at the constant b.
    """

    def __init__(self, old, graphs):
        if len(graphs) != 2:
            raise ValueError("expected one graph per orientation")
        self.old = old
        self.N = old.N
        self.parts = []
        self.edges = []
        self.targets = {}
        self.consecutive = True
        heads = {(i,b):(x,y) for i,b,x,y in old.heads}
        for b, (size, edges) in enumerate(graphs):
            E = tuple(tuple(sorted(e)) for e in edges)
            deg = Counter(x for e in E for x in e)
            if (size < 0 or len(set(E)) != len(E) or
                    any(not 0 <= x < y < size for x,y in E)
                    or max(deg.values(), default=0) > 5):
                raise ValueError("expected simple graph of maximum degree five")
            new = tuple(range(self.N, self.N+size))
            self.N += size
            pairs = [(new[x],new[y]) for x,y in E]
            self.edges.append(tuple(pairs))
            self.parts.append(new)
            if not size:
                continue
            singles = [new[i] for i in range(size) for _ in range(4-deg[i])]
            rail = old.rails[b]
            rows = {i:heads[i,b] for i in rail}
            count = len(pairs)+len(singles)
            wide = len(rail) >= 2*count+4
            if wide:
                # First occurrences in Q+Q+Q[:2] sorted by index. The
                # other ends are shifted by len(Q)+1 sorted positions.
                sites = [rail[min(3*j,2*j+2)] for j in range(count)]
                assert len({v for i in sites for v in rows[i]}) == 2*count
            else:
                self.consecutive = False
                sites = pool_rows(rows, rail, count)
            spent = Counter()
            for i,(x,y) in zip(sites[:len(pairs)],pairs,strict=True):
                spent.update(rows[i])
                heads[i,b] = x,y
            for i,z in zip(sites[len(pairs):],singles,strict=True):
                x,y = rows[i]
                if spent[x] > spent[y]:
                    x,y = y,x
                spent[x] += 1
                heads[i,b] = z,y
            assert set(spent) <= set(old.pools[b])
            # Give two of the released arrivals back per new site.
            # Every pool site loses either zero or one occurrence overall.
            back = [x for x in spent for _ in range(spent[x]-1)]
            extra = 2*size-len(back)
            if not 0 <= extra <= len(spent):
                raise ValueError("short rail gives too few distinct targets")
            available = sorted(spent) if wide else list(spent)
            back = sorted(back+available[:extra])
            if wide:
                assert back == old.pools[b][:2*size]
            for j,z in enumerate(new):
                if wide:
                    x,y = back[2*j:2*j+2]
                else:
                    x,y = back[j],back[j+size]
                if x == y:
                    raise ValueError("short rail repeats a successor")
                heads[z,b] = self.targets[z] = (x,y)
        self.d = self.N-old.N
        self.heads = tuple((i,b,x,y) for (i,b),(x,y) in heads.items())
        self.clauses = literal_rows(self.heads)
        scopes = {frozenset(map(abs,c)) for c in self.clauses}
        assert len(scopes) == len(self.heads) == 2*self.N-self.d
        assert all(len(c) == 3 for c in scopes)
        counts = Counter(abs(x) for c in self.clauses for x in c)
        assert Counter(counts.values()) == {5:3*self.d, 6:self.N-3*self.d} or (
            self.d == 0 and Counter(counts.values()) == {6:self.N})

    def options(self, word):
        """For a fixed old word return the remaining free bits and conflict edges."""
        if len(word) != self.old.N or any(b not in (0,1) for b in word):
            raise ValueError("bad old bits")
        if not satisfied(word, self.old.heads):
            raise ValueError("old clauses fail")
        free, conflicts = {}, []
        for b, sites in enumerate(self.parts):
            for z in sites:
                x,y = self.targets[z]
                free[z] = (0,1) if b in (word[x], word[y]) else (1-b,)
            if tuple(word[:2]) == (b,b):
                conflicts.extend((i,j,b) for i,j in self.edges[b])
        return free, conflicts

    def extend(self, word, extra):
        word, extra = tuple(word), tuple(extra)
        choices, conflicts = self.options(word)
        ans = word+extra
        if (len(extra) != self.d or any(ans[z] not in v for z,v in choices.items())
                or any(ans[i] != b and ans[j] != b for i,j,b in conflicts)):
            raise ValueError("incompatible extension")
        assert satisfied(ans, self.heads)
        return ans

    @classmethod
    def cliques(cls, old, sizes):
        g, minima = [], []
        for parts in sizes:
            edges = []
            m = 0
            for c in parts:
                if not 1 <= c <= 6:
                    raise ValueError("clique sizes from one through six required")
                edges.extend(combinations(range(m,m+c),2))
                m += c
            g.append((m,edges))
            minima.append(prod(c+1 for c in parts))
        out = cls(old, g)
        out.no_count = sum(minima)
        return out

    @classmethod
    def prescribed(cls, s, clauses, n, d):
        # Reuse just the exact-size precursor. None of the unbounded-degree
        # terminal attachments enters this print.
        old = DeficitGuard.prescribed(s, clauses, n, d)
        a = d//2
        def split(r):
            k, t = divmod(r,6)
            return (6,)*k + ((t,) if t else ())
        out = cls.cliques(old.old, (split(a),split(d-a)))
        out.extra = old.extra
        assert (out.N,out.d) == (n,d)
        return out
