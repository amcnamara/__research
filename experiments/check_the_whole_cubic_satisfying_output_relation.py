"""Check a cubic SAT relation, fixed suffix controls and small support circuits."""

from collections import Counter
from itertools import combinations, product
from random import Random

from first_ordered_prefix_under_a_boolean_test import Prefix, cube_pieces, multiply
from first_control_lists_for_ordered_affine_outputs import accept, priority, parity_map
from one_guard_readouts_by_binary_group_products import accepts
from check_ordered_supports_and_cubic_output_walks import spanning_tour
from sidon_interfaces import multiply as field, multiplicity


def mixed():
    rand = Random(630)
    checks = paths = largest = 0
    for n in range(3, 10):
        for trial in range(24):
            guards = [(rand.randrange(1 << (n-i-1)) << (i+1), rand.randrange(2))
                      for i in range(n)]
            terms = [0]+[1 << i for i in range(n)]+[(1 << i) | (1 << j)
                                                    for i, j in combinations(range(n), 2)]
            factors = [set(rand.sample(terms, rand.randrange(1, len(terms))))
                       for _ in range(1+trial % 2)]
            test = {0}
            for p in factors:
                test = multiply(test, p)
            atlas = Prefix(guards, test)
            output = [rand.randrange(1 << n) for _ in range(6)]
            moves = atlas.moves(output)
            largest = max(largest, max(map(len, atlas.levels)))
            for i in range(n+1):
                for y in range(0, 1 << n, 1 << i):
                    checks += 1
                    best = None
                    for z in sorted(range(1 << i), key=priority):
                        x = z | y
                        if (all(accept(p, x) for p in factors) and
                                all(not z >> h & 1 or (((row & x).bit_count() ^ b) & 1)
                                    for h, (row, b) in enumerate(guards[:i]))):
                            best = z
                            break
                    assert atlas.solve(i, y) == best
            for x in range(1 << n):
                if accepts(guards, [], x) and all(accept(p, x) for p in factors):
                    walk = list(atlas.walk(x))
                    assert walk[-1] == atlas.solve(n, 0)
                    for u, v in zip(walk, walk[1:]):
                        step = parity_map(output, u ^ v)
                        assert not step or step in moves
                    paths += 1
    print('168 fixed tests, suffixes, walks, max basis', checks, paths, largest)


def cubic_formula(k, mul):
    """Literal CNF. Inputs 1..k, outputs k+1..2k, followed by private gates."""
    rules = []
    clauses = []

    def gate(x, y, op):
        z = 2*k+len(rules)+1
        rules.append((x, y, op))
        for a, b in product((0, 1), repeat=2):
            clauses.append((-x if a else x, -y if b else y, z if op(a, b) else -z))
        return z

    wires = [(1+i, mul(1 << i, mul(1 << i, 1 << i))) for i in range(k)]
    for i, j in combinations(range(k), 2):
        u, v = 1 << i, 1 << j
        coeff = mul(u, mul(v, v)) ^ mul(v, mul(u, u))
        wires.append((gate(i+1, j+1, int.__and__), coeff))
    for i in range(k):
        chosen = [x for x, c in wires if c >> i & 1]
        head = chosen.pop()
        for x in chosen:
            head = gate(head, x, int.__xor__)
        result = k+i+1
        clauses.extend([(-head, result), (head, -result)])

    def lift(x):
        word = [0]+[(x >> i) & 1 for i in range(2*k)]
        for u, v, op in rules:
            word.append(op(word[u], word[v]))
        return word
    return lift, clauses


def direct():
    for k, f in [(3, 11), (4, 19), (6, 67), (8, 283)]:
        def mul(a, b):
            return field(a, b, k, f)
        target = {x | mul(x, mul(x, x)) << k for x in range(1 << k)}
        assert multiplicity(target) == 2
        seen = Counter()
        for piece, output in cube_pieces(k, mul):
            atlas = Prefix([(0, 1)]*k, piece)
            support = [x for x in range(1 << k) if accept(piece, x)]
            assert len(support) == 2 and atlas.solve(k, 0) in support
            for x in support:
                seen[parity_map(output, x)] += 1
        assert seen == Counter(target)
        lift, clauses = cubic_formula(k, mul)
        # Enumerate the entire displayed (x,y), solving private gates in order.
        accepted = set()
        for x in range(1 << (2*k)):
            word = lift(x)
            if all(any(word[abs(t)] == (t > 0) for t in row) for row in clauses):
                accepted.add(x)
        assert accepted == target
        print('cubic degree bits, variables, clauses, assignments, pieces',
              k, len(lift(0))-1, len(clauses), len(accepted), len(seen)//2)


def sumsets():
    rand = Random(35)
    total = 0
    for _ in range(100):
        rows = [{rand.randrange(128)} for _ in range(5)]
        moves = set()
        for _ in range(30):
            a, b = rand.choices(rows, k=2)
            if rand.randrange(2):
                m = min(a) ^ min(b)
                if m:
                    moves.add(m)
                s = a | b
            else:
                s = {x ^ y for x in a for y in b}
            rows.append(s)
            adj = {x: {x ^ d for d in moves if (x ^ d) in s} for x in s}
            # Greedily extract a Sidon subset with the rest counted as errors.
            good = set()
            pairs = set()
            for x in sorted(s):
                new = {x ^ y for y in good}
                if not new & pairs:
                    good.add(x)
                    pairs.update(new)
            spanning_tour(adj, good)
            total += 1
    print('shared union and sumset gates checked', total)


def private():
    # Last four bits choose one label. Earlier bits are optional copies.
    h = 5
    counts = []
    for rich_label in range(2):
        g = [(1 << (h+rich_label), 0)]*h+[
            (((1 << (4+h))-1) & -(2 << (i+h)), 1) for i in range(4)]
        w = [x for x in range(1 << (4+h)) if accepts(g, [(15 << h, 0)], x)]
        assert set(x >> h for x in w) == {1, 2, 4, 8}
        counts.append(sum(x >> h == 1 for x in w))
        assert len(w) == 35
    assert counts == [32, 1]
    print('same four labels and 35 lifts, valid counts', counts)


if __name__ == '__main__':
    mixed()
    direct()
    sumsets()
    private()
