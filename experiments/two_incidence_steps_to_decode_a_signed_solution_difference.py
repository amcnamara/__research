"""Recover an unordered solution pair from its XOR on a bounded-degree print.

Small multigraph-free test of the two-incidence-step proof. No signed
assignment or active history is given to the decoder. Compare using only
products of incident edges and using all possible products.
"""
from collections import Counter
from itertools import combinations, product
from random import Random


def bit(x, i):
    return x >> i & 1


def avoids(cnf, x):
    return all(any(bit(x, abs(k)-1) == (k > 0) for k in row) for row in cnf)


def pattern(indices, z):
    return tuple((-1)**v*(i+1) for i, v in zip(indices, z))


def rank_solve(equations, n):
    """Return a unique solution or None. Pivot up from low to high."""
    basis = {}
    for row, b in equations:
        while row:
            j = (row & -row).bit_length()-1
            if j not in basis:
                basis[j] = row, b
                break
            a, c = basis[j]
            row, b = row ^ a, b ^ c
        else:
            if b:
                return None
    if len(basis) != n:
        return None
    out = 0
    for i in reversed(range(n)):
        a, c = basis[i]
        out |= (c ^ ((a & out).bit_count() & 1)) << i
    return out


class Print:
    def __init__(self, hops, source):
        edges = [frozenset((i,j+4)) for i in range(4) for j in range(4) if i != j]
        self.n = len(edges)
        self.checks = []
        rows = []
        for v in range(8):
            sites = [j for j, e in enumerate(edges) if v in e]
            self.checks.append(sum(1 << i for i in sites))
            rows.extend(pattern(sites, z) for z in product(range(2), repeat=3) if sum(z)%2)
        # Select independent coordinates by elimination, without finding a
        # codeword satisfying the three-name source.
        info = []
        for i in range(self.n):
            masks = self.checks+[1 << j for j in info+[i]]
            # Rank via all XOR sums of the binary row basis (small test).
            basis = {0}
            for a in masks:
                basis |= {a ^ u for u in basis}
            if len(basis) == 1 << (8+len(info)):
                info.append(i)
        assert len(info) == 5
        rows.extend(tuple((1 if k>0 else -1)*(info[abs(k)-1]+1) for k in c)
                    for c in source)
        self.pairs = {}
        for i, j in combinations(range(self.n), 2):
            a, b = edges[i], edges[j]
            if a & b or hops > 2 or hops == 2 and any(e & a and e & b for e in edges):
                k = self.n+len(self.pairs)
                self.pairs[i,j] = k
                rows.extend(pattern((i,j,k), (x,y,1-x*y))
                            for x, y in product(range(2), repeat=2))
        self.width = self.n+len(self.pairs)
        # Public affine recoding of every variable, independent of solutions.
        rng = Random(9173)
        self.names = rng.sample(range(self.width), self.width)
        self.gauge = rng.getrandbits(self.width)
        def rename(k):
            j = abs(k)-1
            return (1+self.names[j]) * (1 if (k>0) ^ bit(self.gauge,j) else -1)
        self.rows = [tuple(rename(k) for k in c) for c in rows]
        assert all(len(set(map(abs, c))) == 3 for c in self.rows)
        degrees = Counter(abs(k) for c in self.rows for k in c)
        assert len(degrees) == self.width and max(degrees.values()) <= 60

    def emit(self, x):
        full = x ^ sum((bit(x,i) & bit(x,j)) << k for (i,j), k in self.pairs.items())
        return sum(bit(full ^ self.gauge, i) << s for i,s in enumerate(self.names))

    def decode(self, delta):
        d = sum(bit(delta,s) << i for i,s in enumerate(self.names))
        active = [j for j in range(self.n) if bit(d,j)]
        if not active:
            return None
        # The first differing site orients the two candidates. The public
        # product slots give linear equations on all bits in their union.
        eq = [(r, 0) for r in self.checks]+[(1 << active[0], 0)]
        for (i,j), k in self.pairs.items():
            f,g = bit(d,i),bit(d,j)
            eq.append(((g << i) ^ (f << j), bit(d,k) ^ (f & g)))
        x = rank_solve(eq, self.n)
        if x is None:
            return None
        a = self.emit(x)
        b = self.emit(x ^ (d % (1 << self.n)))
        if a^b == delta and avoids(self.rows,a) and avoids(self.rows,b):
            return {a,b}
        return None


def main():
    bad = [pattern(range(3),z) for z in product(range(2), repeat=3)]
    for kind, source, count in (("open", [],32), ("one", [bad[3]],28),
                                ("alone", bad[1:],4), ("dead",bad,0)):
        for h in (1,2,3):
            f = Print(h,source)
            words = [x for j in range(1 << f.n)
                     if all(not (j & r).bit_count()%2 for r in f.checks)
                     if avoids(f.rows, x := f.emit(j))]
            assert len(set(words)) == len(words) == count
            by_delta = Counter(x^y for x,y in combinations(words,2))
            recovered = sum(f.decode(x^y)=={x,y} for x,y in combinations(words,2))
            assert recovered == sum(v == 1 for v in by_delta.values()) or h == 1
            if h >= 2:
                assert recovered == count*(count-1)//2 == len(by_delta)
            if kind == "open" and h == 1:
                assert recovered < count*(count-1)//2 and max(by_delta.values()) >= 2
            assert f.decode(0) is None
            print(kind, h, "vars rows",f.width,len(f.rows),"W",count,"pairs",
                  count*(count-1)//2, "distinct",len(by_delta),
                  "max",max(by_delta.values(),default=0),"recovered",recovered)


if __name__ == "__main__":
    main()
