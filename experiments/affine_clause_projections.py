"""Exact controls for rank-three dense tilted projectors and color residuals."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def rank(words):
    basis = {}
    for word in words:
        while word:
            i = word.bit_length() - 1
            if i not in basis:
                basis[i] = word
                break
            word ^= basis[i]
    return len(basis)


def syndrome(x, forms):
    return sum(parity(x & row) << i for i, row in enumerate(forms))


def cosets(n, forms):
    span = [0]
    for row in forms:
        span.extend([point ^ row for point in span])
    pending = set(range(1 << n))
    while pending:
        rep = min(pending)
        points = [rep ^ entry for entry in span]
        pending.difference_update(points)
        yield points


def projection_controls():
    # The constant total squared norm of a full tilted product is omitted.
    rng = Random(414)
    coset_checks = word_checks = 0
    n = 5
    for k in (1, 2, 3):
        for _ in range(3):
            forms = []
            while len(forms) < k:
                nxt = rng.randrange(1, 1 << n)
                if rank(forms + [nxt]) > len(forms):
                    forms.append(nxt)
            for t in [Fraction(1, 2), Fraction(2, 3), Fraction(1)]:
                powers = [t**i for i in range(n + 1)]
                for bad in range(1 << k):
                    contributions = [Fraction()] * (1 << n)
                    for block in cosets(n, forms):
                        max_weight = max(s.bit_count() for s in block)
                        v = [(-1)**parity(bad & h) * powers[max_weight-s.bit_count()]
                             for h, s in enumerate(block)]
                        length2 = sum(c*c for c in v)
                        assert max(map(abs, v)) == 1
                        for x in range(1 << n):
                            dot = sum(a * powers[s.bit_count()] * (-1)**parity(x & s)
                                      for a, s in zip(v, block))
                            assert bool(dot) == (syndrome(x, forms) == bad)
                            contributions[x] += dot**2 / length2
                        coset_checks += 1
                    for x, energy in enumerate(contributions):
                        assert (energy > 0) == (syndrome(x, forms) == bad)
                        if t == 1:
                            assert energy == (1 << n) * (syndrome(x, forms) == bad)
                        word_checks += 1
    return coset_checks, word_checks


def color_controls():
    # Every subset of up to four edges in a five-cycle is a forest. Use the
    # stronger hull test including the positive color domain on every site.
    n = 5
    edges = [(i, (i+1) % n) for i in range(n)]
    full_hulls = 0
    for count in range(n):
        for chosen in combinations(edges, count):
            words = [sum(c << (2*i) for i, c in enumerate(colors))
                     for colors in product((1, 2, 3), repeat=n)
                     if all(colors[i] != colors[j] for i, j in chosen)]
            assert rank([x ^ words[0] for x in words]) == 2*n
            full_hulls += 1

    # A K4 missing one edge is the smallest equality gadget. Each old edge
    # becomes an equality gadget and one ordinary inequality, also when its
    # terminals happen to have the same old color.
    gadget_edges = [edge for edge in combinations(range(4), 2) if edge != (0, 1)]
    comparisons = 0
    for c0, c1 in product((1, 2, 3), repeat=2):
        best = len(gadget_edges) + 1
        for rest in product((1, 2, 3), repeat=3):
            colors = (c0,) + rest
            bad = sum(colors[i] == colors[j] for i, j in gadget_edges)
            best = min(best, bad + (colors[1] == c1))
        assert best == (c0 == c1)
        comparisons += 1
    return full_hulls, comparisons


def raw_compiler_controls():
    # Variables 0,1 and 2,3 are the two old colors; 4,5 are the XOR outputs.
    clauses = []
    for a, b, o in [(0, 2, 4), (1, 3, 5)]:
        for x, y in product((0, 1), repeat=2):
            clauses.append(((a, b, o), x | (y << 1) | ((x ^ y ^ 1) << 2)))
    pairs = [(0, 1), (2, 3), (4, 5)]
    for i, pair in enumerate(pairs):
        zero = 6 + 3*i
        pin_scope = tuple(range(zero, zero + 3))
        clauses.extend((pin_scope, forbidden) for forbidden in range(1, 8))
        clauses.append((pair + (zero,), 0))
    models = [0] * 16
    for word in range(1 << 15):
        if all(any((word >> var ^ bad >> pos) & 1 for pos, var in enumerate(scope))
               for scope, bad in clauses):
            models[word & 15] += 1
    for word, count in enumerate(models):
        c, d = word & 3, word >> 2
        assert count == (bool(c) and bool(d) and c != d)
    return len(clauses), sum(models), 1 << 15


def color_moment_controls():
    # K4 minus 01 forces colors 0 and 1 equal in every genuine coloring.
    # Each three-site restriction of a fictitious four-clique instead admits
    # the consistent uniform injection into three colors.
    edges = [e for e in combinations(range(4), 2) if e != (0, 1)]
    sites = range(4)
    colors = (1, 2, 3)
    genuine = [sum(c << (2*i) for i, c in enumerate(word))
               for word in product(colors, repeat=4)
               if all(word[i] != word[j] for i, j in edges)]
    assert genuine and all(w & 3 == (w >> 2) & 3 for w in genuine)
    moments = []
    vertex_support = []
    for mask in range(256):
        support = tuple(i for i in sites if (mask >> (2*i)) & 3)
        vertex_support.append(set(support))
        value = Fraction(0)
        if len(support) <= 3:
            injections = list(permutations(colors, len(support)))
            for assign in injections:
                bits = sum(c << (2*i) for i, c in zip(support, assign))
                value += Fraction((-1)**parity(bits & mask), len(injections))
        moments.append(value)

    tests = [([1 << (2*i), 2 << (2*i)], {i}) for i in sites]
    tests += [([base << (2*i) ^ base << (2*j) for base in (1, 2)], {i, j})
              for i, j in edges]
    interior = 0
    positive_energies = 0
    for t in [Fraction(1, 3), Fraction(1, 2)]:
        phi = [t**s.bit_count() * moment for s, moment in enumerate(moments)]
        energy = Fraction(0)
        support_bound = Fraction(0)
        for forms, local in tests:
            for block in cosets(8, forms):
                vector = [t**(-s.bit_count()) for s in block]
                dot = sum(c*phi[s] for c, s in zip(vector, block))
                union = local.union(*(vertex_support[s] for s in block))
                if len(union) <= 3:
                    assert dot == 0
                    interior += 1
                else:
                    support_bound += sum(phi[s]**2 for s in block)
                energy += dot**2 / sum(c*c for c in vector)
        assert 0 < energy <= support_bound
        positive_energies += 1
        # P=1-[colors equal] has Walsh support on the 4 comparison masks.
        masks = [0, 1 ^ 4, 2 ^ 8, 3 ^ 12]
        coeffs = [Fraction(3, 4)] + [-Fraction(1, 4)]*3
        assert sum(c*phi[s]/t**s.bit_count() for c, s in zip(coeffs, masks)) == 1
        assert all(sum(c*(-1)**parity(s & w) for c, s in zip(coeffs, masks)) == 0
                   for w in genuine)
    return len(genuine), interior, positive_energies


if __name__ == "__main__":
    print("Dense projector blocks and tilted words:", projection_controls())
    print("Full affine forest hulls and equality gadget optima:", color_controls())
    print("Proper clauses, unique color completions, tested raw words:", raw_compiler_controls())
    print("Genuine diamond words, canceled interior blocks, positive trial energies:", color_moment_controls())
