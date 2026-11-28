"""Exact transfer, cluster and edge reinsertion checks on finite tubes."""

from fractions import Fraction as Q
from itertools import combinations, product


def transfer(width, length, odds):
    states = list(product((-1, 1), repeat=width))
    edges = list(combinations(range(width), 2))
    internal = {s: odds**sum(s[i] == s[j] for i, j in edges) for s in states}
    z = {s: internal[s] * (s[0] == 1) for s in states}
    for _ in range(length):
        z = {t: internal[t] * sum(k * odds**sum(a == b for a, b in zip(s, t))
                                  for s, k in z.items()) for t in states}
    return Q(sum(s[0]*k for s, k in z.items()), sum(z.values()))


def direct(width, length, odds):
    edges = [(i*width+s, i*width+t) for i in range(length+1)
             for s, t in combinations(range(width), 2)]
    edges += [(i, i+width) for i in range(width*length)]
    total = moment = 0
    for bits in product((-1, 1), repeat=width*(length+1)):
        weight = odds**sum(bits[s] == bits[t] for s, t in edges)
        total += weight
        moment += weight * bits[0] * bits[-width]
    return Q(moment, total)


def terminal_with_edge(old, transmission):
    total = moment = Q(0)
    for u, v, w in product((-1, 1), repeat=3):
        mass = (1+old*u*v) * (1+transmission*u*w) * (1 + (w == v))
        total += mass
        moment += mass*v*w
    return moment / total


def layer_events():
    edges = list(combinations(range(4), 2))
    checks = 0
    for failure in (Q(1, 9), Q(1, 25), Q(1, 63)):
        no_giant = Q(0)
        for flags in product((0, 1), repeat=len(edges)):
            parts = [{s} for s in range(4)]
            for (i, j), open_bond in zip(edges, flags):
                if open_bond:
                    a = next(p for p in parts if i in p)
                    b = next(p for p in parts if j in p)
                    if a != b:
                        a.update(b)
                        parts.remove(b)
            if max(map(len, parts)) <= 3:
                no_giant += failure**flags.count(0)*(1-failure)**flags.count(1)
        # K4 has expansion 2 through half-size.
        assert no_giant <= 2**4 * failure**2
        checks += 1
    return checks


if __name__ == "__main__":
    transfers = gap = 0
    for width in (2, 3, 4):
        for odds in (2, 8, 64):
            for length in (1, 2, 4, 8):
                t = transfer(width, length, odds)
                if width*(length+1) <= 12:
                    assert direct(width, length, odds) == t
                    transfers += 1
                for c in (Q(-63, 65), Q(63, 65), Q(-1, 3), Q(0), Q(1, 3)):
                    probe = terminal_with_edge(c, t)
                    assert probe == (1+3*t*c)/(3+t*c)
                    old = (1+3*c)/(3+c)
                    assert abs(probe-old) <= 2*(1-t)
                    if t > Q(99, 100) and abs(old) > Q(9, 10):
                        assert abs(probe) > Q(85, 100) and probe * old > 0
                    gap += 1
    print("Direct tube transfers, reinserted probes, exact layer bounds:",
          transfers, gap, layer_events())
