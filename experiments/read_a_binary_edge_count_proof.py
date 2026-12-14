"""Small independent checker. Input graph and an ordered JSONL arithmetic proof.

Old edge numbers run from one in lexicographic order on unordered pairs.
Each line adds exactly one polynomial to the reference list. Position zero
is the zero polynomial. An extension line allocates the next fresh name.
There is no supplied barrier, embedding, edge chart, or matching promise.
"""
from itertools import product
import json


def indicator(edges):
    # One minus the sum of all satisfying assignments, expanded literally.
    out = {()}
    for chosen in edges:
        terms = {(chosen,)}
        for i in edges:
            if i != chosen:
                terms |= {tuple(sorted((*m, i))) for m in terms}
        out ^= terms
    return out


def require(condition):
    if not condition:
        raise ValueError('invalid binary edge proof')


def verify(n, edges, events, cap):
    require(type(n) is int and n >= 0 and type(cap) is int and cap >= 0)
    incident = [[] for _ in range(n)]
    edges = sorted(tuple(sorted(e)) for e in edges)
    require(len(set(edges)) == len(edges))
    for i, (a, b) in enumerate(edges, 1):
        require(type(a) is type(b) is int and 0 <= a < b < n)
        incident[a].append(i)
        incident[b].append(i)
    # The directly checked records concern graphs of degree at most five.
    require(all(len(e) <= 5 for e in incident))
    old = [indicator(e) for e in incident]
    polynomials = [set()]
    height = [0]*(1+len(edges))
    peak = ands = xors = uses = 0
    done = False
    for event in events:
        tag, *args = event
        if tag == 'vertex':
            v, = args
            require(type(v) is int and 0 <= v < n)
            p = old[v]
        elif tag == 'field':
            v, = args
            require(type(v) is int and 0 < v < len(height))
            p = {(v,), (v, v)}
        elif tag in ('and', 'xor'):
            u, v = args
            require(all(type(a) is int and 0 < abs(a) < len(height) for a in (u, v)))
            require(abs(u) != abs(v))
            a, b = {(abs(u),)}, {(abs(v),)}
            if u < 0:
                a.add(())
            if v < 0:
                b.add(())
            z = len(height)
            height.append(max(height[abs(u)], height[abs(v)]) + (tag == 'and'))
            if tag == 'and':
                p = {tuple(sorted(x+y)) for x, y in product(a, b)}
                ands += 1
            else:
                p = a ^ b
                xors += 1
            p.add((z,))
        elif tag == 'sum':
            terms, = args
            require(terms)
            p = set()
            for i, mon in terms:
                require(type(i) is int and 0 <= i < len(polynomials))
                require(all(type(k) is int and 0 < k < len(height) for k in mon))
                for m in polynomials[i]:
                    peak = max(peak, len(m)+len(mon))
                    require(peak <= cap)
                    p.symmetric_difference_update((tuple(sorted((*m, *mon))),))
                uses += 1 + len(mon)
        else:
            raise ValueError('unknown instruction')
        peak = max(peak, max(map(len, p), default=0))
        require(peak <= cap)
        polynomials.append(p)
        done |= p == {()}
    require(done)
    return dict(peak=peak, depth=max(height), ands=ands, xors=xors,
                entries=len(polynomials)-1, uses=uses)


if __name__ == '__main__':
    import sys
    with open(sys.argv[1]) as stream:
        n, edges, cap = json.loads(next(stream))
        print(verify(n, edges, map(json.loads, stream), cap))
