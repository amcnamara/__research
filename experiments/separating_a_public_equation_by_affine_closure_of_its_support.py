"""Cubic identities on the support of a public row combination.

The indexed truth table in the elimination has only the row selectors of
weight one, two or three. No assignments from the hidden base are required.
"""

from functools import lru_cache
from itertools import combinations

from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    acquire, bits, evaluate, filtered, units)


def supports(n,d):
    for j in range(min(n,d)+1):
        yield tuple(map(sum,combinations(units(n),j)))


class Probe:
    def __init__(self,n,rows):
        self.n = n
        self.rows = tuple(map(frozenset,rows))
        if n<0 or any(t<0 or t.bit_count()>2 or t.bit_length()>n
                      for f in self.rows for t in f):
            raise ValueError("expected Boolean quadratics")
        self.m = len(self.rows)
        self.at = lru_cache(maxsize=16384)(self.evaluate)
        self.polar = lru_cache(maxsize=16384)(self.columns)

    def evaluate(self,x):
        return sum(evaluate(f,x)<<i for i,f in enumerate(self.rows))

    def columns(self,d):
        v = self.at(d)^self.at(0)
        return [v^self.at(j^d)^self.at(j) for j in units(self.n)]

    def collisions(self,degree=1):
        """Try equal values at sparse probes before full cubic elimination.

        On each fiber a, all polar columns for differences within it yield
        relations a(c)B(c)=0. A sum B=a immediately gives a(c)=0.
        """
        spaces = {}
        for layer in supports(self.n,degree):
            for x in layer:
                a = self.at(x)
                if not a:
                    continue
                if a not in spaces:
                    spaces[a] = (x,{})
                    continue
                y,span = spaces[a]
                for v in self.polar(x^y):
                    while v:
                        i = v.bit_length()-1
                        if i not in span:
                            span[i] = v
                            break
                        v ^= span[i]
                rest = a
                while rest and rest.bit_length()-1 in span:
                    rest ^= span[rest.bit_length()-1]
                if not rest:
                    return a
        return None

    def cubic(self):
        """One nonzero linear consequence, or None after complete elimination."""
        m = self.m
        if m==0:
            return None,0
        patterns = [c for layer in supports(m,3) for c in layer if c]
        tests = [sum(1<<j for j,c in enumerate(patterns) if c&i)
                 for i in units(m)]
        @lru_cache(maxsize=16384)
        def encode(v):
            result = 0
            for b in bits(v):
                result ^= tests[b.bit_length()-1]
            return result

        span = {}
        def include(v,tag=0):
            while v:
                i = v.bit_length()-1
                old = span.get(i)
                if old is None:
                    span[i] = v,tag
                    return 0
                v ^= old[0]
                tag ^= old[1]
            return tag

        for i,row in enumerate(tests):
            if include(row,1<<i):
                raise ArithmeticError('dependent selector coordinates')
        layers = list(supports(self.n,3))
        steps = 0
        for i,left in enumerate(layers):
            for j,right in enumerate(layers[:i+1]):
                if i+j>5:
                    continue
                for x in left:
                    first = encode(self.at(x))
                    if not first:
                        continue
                    for y in right:
                        if i==j and y>=x:
                            continue
                        pair = first & encode(self.at(y))
                        if not pair:
                            continue
                        for d in self.polar(x^y):
                            steps += 1
                            if d:
                                hit = include(pair & encode(d))
                                if hit:
                                    return hit,steps
        return None,steps

    def solve(self,quick=True):
        b = self.collisions() if quick else None
        steps = 0
        if b is None:
            b,steps = self.cubic()
        if not b:
            return None,None,steps
        j = b.bit_length()-1
        base = [f^self.rows[j] if b>>i&1 else f
                for i,f in enumerate(self.rows) if i!=j]
        w,_ = filtered(self.n,base,self.rows[j])
        if w is not None and self.at(w):
            raise ArithmeticError("invalid candidate")
        return w,b,steps


def read(rows):
    rows = tuple(rows)
    data = acquire(rows)
    if data is None:
        return None,None,0
    n,F,expand,_,_ = data
    w,b,steps = Probe(n,F).solve()
    if w is None:
        return None,b,steps
    z = expand(w)
    if not all(any(z[abs(i)]==int(i>0) for i in c) for c in rows):
        raise ArithmeticError("invalid public expansion")
    return z,b,steps
