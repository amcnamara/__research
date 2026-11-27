"""Kneser triangle rigidity, exact six atoms, signed physical decompositions."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from subprocess import run

from one_overlap_packing import prism


def kneser(b):
    masks = [sum(1 << i for i in s) for s in combinations(range(3*b), b)]
    edges = [(i, j) for i, j in combinations(range(len(masks)), 2) if not masks[i] & masks[j]]
    return masks, edges


def three_colorable(vertices, edges):
    text = ['(set-logic QF_FD)', '(set-option :timeout 8000)']
    for i in range(vertices):
        for k in range(3):
            text.append(f'(declare-const p{i}_{k} Bool)')
        text.append(f'(assert ((_ pbeq 1 1 1 1) p{i}_0 p{i}_1 p{i}_2))')
    for i, j in edges:
        for k in range(3):
            text.append(f'(assert (or (not p{i}_{k}) (not p{j}_{k})))')
    text.extend(['(assert p0_0)', '(check-sat)'])
    result = run(['z3', '-in'], input='\n'.join(text), text=True, capture_output=True, check=True)
    assert result.stdout.strip() in ('sat', 'unsat'), result.stdout
    return result.stdout.strip() == 'sat'


def tensor_graph(n, h, s, t, y_edges, y_size):
    base = prism(n, h, s, t)[:-1]
    edges = []
    for a, b in base:
        for u, v in y_edges:
            edges.extend([(a*y_size+u, b*y_size+v), (a*y_size+v, b*y_size+u)])
    u, v = y_edges[0]
    edges.append((3*s*y_size+u, 3*t*y_size+v))
    return edges


def physical(edges, vertex_masks, weights):
    """One signed atom has numerator -1 and the remaining four have numerator +1."""
    whole = (1 << len(weights))-1
    mass = sum(weights)
    assert mass == 3 and weights == [1, 1, 1, 1, -1]
    rows = []
    masks = []
    terms = defaultdict(list)
    def col(mask):
        masks.append(mask)
        return len(masks)-1
    for u, v in edges:
        a, b = vertex_masks[u], vertex_masks[v]
        assert not (a & b)
        z = col(whole ^ (a | b))
        for _ in range(3):
            i, j = col(a), col(b)
            terms[u].append(i)
            terms[v].append(j)
            rows.append((i, j, z))
    for v, group in terms.items():
        missing = whole ^ vertex_masks[v]
        for shift in (0, 1):
            for p in range(0, len(group), 3):
                first = next(1 << j for j in range(4) if missing & (1 << j))
                l, r = col(first), col(missing ^ first)
                for k in range(3):
                    rows.append((group[(p+k+shift) % len(group)], l, r))
    all_bits = whole
    assert len(masks) == len(rows)
    assert all(sum(w for j, w in enumerate(weights) if mask & (1 << j)) == mass//3 for mask in set(masks))
    for i, j, k in rows:
        a, b, c = masks[i], masks[j], masks[k]
        assert not ((a & b) | (a & c) | (b & c)) and (a | b | c) == all_bits
    return len(rows)


def integral(edges, vertex_masks, b):
    whole = (1 << (3*b))-1
    tests = 0
    for u, v in edges:
        a, c = vertex_masks[u], vertex_masks[v]
        assert a.bit_count() == c.bit_count() == b and not a & c
        z = whole ^ (a | c)
        assert z.bit_count() == b
        for mask in (a, c):
            rest = [1 << j for j in range(3*b) if not mask & (1 << j)]
            left = sum(rest[:b])
            right = sum(rest[b:])
            assert left.bit_count() == right.bit_count() == b and (left | right | mask) == whole
        tests += 1
    return tests


def atom_controls():
    rng = Random(1735)
    pairs = small = 0
    for weights in [(1, 1, 1), (2, 2, 1, 1), (3, 2, 2, 1, 1), (1,)*6, (2, 1, 1, 1, 1)]:
        h = len(weights)
        whole = (1 << h)-1
        options = [mask for mask in range(1, whole+1) if 3*sum(weights[k] for k in range(h) if mask & (1 << k)) == sum(weights)]
        states = list(product(options, repeat=3))
        for state in states:
            a, b, c = state
            if (a & b) | (a & c) | (b & c):
                continue
            assert (a | b | c) == whole
            if h <= 5:
                assert min(mask.bit_count() for mask in state) == 1
                small += 1
        for _ in range(15000):
            s = rng.choice(states)
            t = rng.choice(states)
            if any(s[i] & t[j] for i in range(3) for j in range(3) if i != j):
                continue
            repeated = (s[0] & s[1]) | (s[0] & s[2]) | (s[1] & s[2])
            if not repeated:
                assert s == t
            else:
                assert not (repeated & (t[0] | t[1] | t[2]))
            pairs += 1
    return pairs, small


if __name__ == '__main__':
    masks, y = kneser(2)
    assert not three_colorable(len(masks), y)
    outcomes = Counter()
    for positive in (False, True):
        h = [p for p in combinations(range(4), 2) if p != (0, 1) and not (positive and p == (2, 3))]
        edges = tensor_graph(4, h, 0, 1, y, len(masks))
        planted = [(a+i) % 3 for a in (0, 0, 1, 2) for i in range(3) for _ in masks]
        bad, = [(u, v) for u, v in edges if planted[u] == planted[v]]
        planted[bad[0]] = 3
        assert all(planted[u] != planted[v] for u, v in edges)
        outcomes['Kneser edge controls'] += integral(edges, masks*12, 2)
        outcomes['signed perfect rows'] += physical(edges, [1 << c for c in planted], [1, 1, 1, 1, -1])
        assert three_colorable(12*len(masks), edges) == positive
        outcomes['end decisions'] += 1
    print(dict(outcomes), 'admissible neighboring weighted states and small partitions', atom_controls())
