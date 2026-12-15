"""Test the directed Eulerian linkage reduction, including coincident endpoints.

The tiny decision routine below is exponential. A time guarantee for large
instances would require the separate Eulerian edge-disjoint paths theorem.
"""
from collections import Counter
from itertools import permutations, product

from switches_for_a_late_third_colour_in_the_signed_clauses import two_colours


def imbalance(E, pins):
    B = Counter()
    for e, c in pins.items():
        u, v = E[e]
        B[v, c] += 1
        B[u, c] -= 1
    return B


def tiny(G, D):
    # D gives ordered needs (s,t). Check that adding (t,s) restores balance.
    count = Counter()
    for u, v in [*G.values(), *((t, s) for s, t in D)]:
        count[u] += 1
        count[v] -= 1
    assert not any(count.values())
    if not D:
        return True
    s, t = D[0]
    if s == t:
        return tiny(G, D[1:])
    for e, (u, v) in G.items():
        if u == s and tiny({k:x for k,x in G.items() if k != e}, [(v,t)]+D[1:]):
            return True
    return False


def reduce(E, pins, decide):
    B = imbalance(E, pins)
    groups = []
    for c in range(3):
        sources = [v for v, a in B for _ in range(B[v, a]) if a == c]
        sinks = [v for v, a in B for _ in range(-B[v, a]) if a == c]
        assert len(sources) == len(sinks)
        groups.append((sources, sinks))
    F = {e: a for e, a in E.items() if e not in pins}
    for ends in product(*(permutations(t) for _, t in groups)):
        D = [(x, y, c) for c, (s, _) in enumerate(groups) for x, y in zip(s, ends[c])]
        if not decide(F, [(u,v) for u,v,c in D]):
            continue
        W, G = pins.copy(), F.copy()
        while D:
            s,t,c = D.pop()
            if s == t:
                continue
            for e, (u, v) in list(G.items()):
                if u != s:
                    continue
                H = G.copy()
                H.pop(e)
                if decide(H, [(x,y) for x,y,_ in D]+[(v,t)]):
                    G = H
                    W[e] = c
                    D.append((v,t,c))
                    break
            else:
                raise AssertionError("no first edge")
        W.update(dict.fromkeys(G, 0))
        assert not any(imbalance(E, W).values())
        return W
    return False


def test():
    outcomes = Counter()
    for t in [(1,2,0,2,0,1), (1,1,2,2,0,0), (0,2,1,0,2,1)]:
        E = {i: (i//2, v) for i,v in enumerate(t)}
        words = [w for w in product(range(3), repeat=6)
                 if not any(imbalance(E, dict(enumerate(w))).values())]
        for a in product(range(4), repeat=6):
            P = {i:c for i,c in enumerate(a) if c < 3}
            want = any(all(w[i]==c for i,c in P.items()) for w in words)
            got = reduce(E,P,tiny)
            assert bool(got) == want
            if len(set(P.values())) <= 2:
                assert bool(two_colours(E, P)) == want
            outcomes[want] += 1
    print("joint", outcomes)
    # Long balanced pin lists with all colours in use, and then one hole.
    P = {2*j+i: ((j//200)%3) for j in range(601) for i in (0,1)}
    # Use two local opposite arcs per pair of neighbours.
    E = {2*j+i: ((j+i)%601, (j+1-i)%601) for j in range(601) for i in (0,1)}
    for hole in (False, True):
        if hole:
            del P[9]
        assert sum(max(x,0) for x in imbalance(E,P).values()) == int(hole)
        assert reduce(E,P,tiny)
    print("balanced 1202, one missing 1201")


if __name__ == "__main__":
    test()
