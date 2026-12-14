"""Small regression for the fixed polar control in the literature comparison."""
from itertools import combinations, product


def check(n):
    names = tuple(range(n))
    pairs = tuple(combinations(names, 2))
    triples = tuple(combinations(names, 3))
    slots = [(t, mask) for t in triples for mask in range(8)]
    # mask records the unique falsifying values on that triple.
    anchors = [(a, b, r) for a, b, r in product(range(2), repeat=3)
               if a*b == 1 and a*r == 0]
    assert anchors == [(1, 1, 0)]
    a, _, r = anchors[0]
    # Edges encode every ordered output's quadratic part, including unused slots.
    edges = [('a', 'b'), ('a', 'r')]
    edges += list(pairs) + [((i, j), k) for i, j, k in triples]
    edges += [('r', key) for key in (*names, *pairs, *triples, *slots)]
    assert len({frozenset(e) for e in edges}) == len(edges)
    assert len(set().union(*edges)) == 3 + n + len(pairs) + len(triples) + len(slots)
    comparisons = 0
    for x in product(range(2), repeat=n):
        words = []
        for bits in product(range(2), repeat=len(pairs) + len(triples)):
            m = dict(zip(pairs + triples, bits, strict=True))
            if any(x[i]*x[j] != m[i, j] for i, j in pairs):
                continue
            if any(m[i, j]*x[k] != m[i, j, k] for i, j, k in triples):
                continue
            words.append({(): a, **{(i,): x[i] for i in names}, **m})
        assert len(words) == 1
        linear, false = 0, 0
        for row, (t, mask) in enumerate(slots):
            # Expand the vanishing clause polynomial in the named monomials.
            value = 0
            for subset in range(8):
                if (subset & mask) == mask:
                    value ^= words[0][tuple(i for j, i in enumerate(t) if subset >> j & 1)]
            assert r*0 == r*1 == 0
            linear |= value << row
            false |= int(sum(x[i] << j for j, i in enumerate(t)) == mask) << row
        assert linear == false
        if n == 3:
            for active in range(256):
                assert bool(active & linear) == bool(active & (1 << sum(x[i] << i for i in names)))
                comparisons += 1
        else:
            comparisons += len(slots)
    print(n, 'variables,', len(edges), 'independent polar rows,', comparisons, 'comparisons')


if __name__ == '__main__':
    check(3)
    check(4)
