"""Check failed switch values by at most two further binary choices.

Input is a signed primary CNF on names 1..n. The only witness information
used at construction is the result of unit propagation in the signed rows.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from types import SimpleNamespace

from paying_for_unbalanced_branches_of_a_signed_prism_guard import CombinedExtension


class UnitTest:
    def __init__(self, rows):
        self.rows = tuple(tuple(row) for row in rows)
        self.hits = defaultdict(list)
        self.units = []
        self.length = []
        for i, row in enumerate(self.rows):
            if not 1 <= len(row) <= 3 or len(set(map(abs, row))) != len(row) or 0 in row:
                raise ValueError('expected nonempty proper clauses of width at most three')
            self.length.append(len(row))
            if len(row) == 1:
                self.units.append(row[0])
            for v in row:
                self.hits[v].append(i)

    def close(self, literals):
        have = set()
        queue = deque(self.units)
        queue.extend(literals)
        left = self.length.copy()
        while queue:
            x = queue.popleft()
            if x in have:
                continue
            if -x in have:
                return None
            have.add(x)
            for i in self.hits[x]:
                left[i] = -1
            for i in self.hits[-x]:
                if left[i] < 0:
                    continue
                left[i] -= 1
                if left[i] == 0:
                    return None
                if left[i] == 1:
                    queue.append(next(y for y in self.rows[i] if -y not in have))
        return have

    def isolated(self, sign):
        """Endpoints of isolated edges among the triples shortened by sign."""
        graph = [tuple(abs(y) for y in self.rows[i] if y != -sign)
                 for i in self.hits[-sign] if self.length[i] == 3]
        degree = Counter(v for edge in graph for v in edge)
        return sorted(v for edge in graph if all(degree[u] == 1 for u in edge) for v in edge)

    def refute(self, sign):
        if self.close((sign,)) is None:
            return ()
        pool = self.isolated(sign)
        if len(pool) <= 6:
            for x, y in combinations(pool, 2):
                if all(self.close((sign, u, v)) is None for u, v in product((x,-x), (y,-y))):
                    return x, y
        return None


class TwoBitExtension:
    """Learn certified literals simultaneously, then run the previous reader."""
    def __init__(self, n, clauses):
        self.n = n
        self.clauses = tuple(tuple(c) for c in clauses)
        if any(not 1 <= abs(x) <= n for c in self.clauses for x in c):
            raise ValueError('invalid primary name')
        self.branch = None
        self.rejections = {}
        if () in self.clauses:
            return
        test = UnitTest(self.clauses)
        candidates = sorted({abs(v) for c in self.clauses if len(c) <= 2 for v in c})
        for v in candidates:
            for sign in (v, -v):
                pair = test.refute(sign)
                if pair is not None:
                    self.rejections[sign] = pair
        self.forced = test.close(-x for x in self.rejections)
        if self.forced is None:
            return
        residual = tuple(tuple(x for x in row if -x not in self.forced)
                         for row in self.clauses if self.forced.isdisjoint(row))
        # Failure to construct this last forest is a refusal, never a NO.
        self.branch = CombinedExtension(SimpleNamespace(n=n, clauses=residual))

    def solve(self, pins):
        if not all(1 <= x <= self.n and b in (0, 1) for x, b in pins.items()):
            raise ValueError('invalid pin')
        if self.branch is None or any((x if b == 0 else -x) in self.forced
                                      for x, b in pins.items()):
            return None
        word = self.branch.solve({abs(x): int(x > 0) for x in self.forced} | pins)
        if word is not None:
            assert all(word[x-1] == b for x, b in pins.items())
            assert all(any(word[abs(y)-1] == (y > 0) for y in r) for r in self.clauses)
        return word

    def extension(self, prefix=()):
        return self.solve(dict(enumerate(prefix, 1)))
