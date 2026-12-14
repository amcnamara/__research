"""Direct selector averages, witness recovery, equality and color consistency."""
from itertools import product, combinations
from random import Random

from one_guard_readouts_by_binary_group_products import Evaluation, accepts, truth, find


def compare(rows, tests, activity, degree):
    n = len(rows)
    ev = Evaluation(rows, tests, activity, degree)
    correct = [0]*ev.group.size
    support = set()
    for u in range(1 << n):
        word, w = 0, 1
        for i in reversed(range(n)):
            v = (u >> i) & 1
            word |= (v * truth(rows[i], word)) << i
            w = ev.group.mul(w, activity[i] ^ 1 ^ v)
        j = sum(((m & word).bit_count() % 2) << j for j, (m, _) in enumerate(tests))
        correct[j] ^= w
        support.add(j)
    assert ev.out == correct
    hits = 0
    for t in range(ev.group.size):
        word = ev.witness(t)
        if word is not None:
            assert correct[t] and t in support
            assert accepts(rows, [(m, 1 ^ ((t >> j) & 1)) for j, (m, _) in enumerate(tests)], word)
            hits += 1
        else:
            assert not correct[t]
    return hits, len(support)


def interpolation():
    rand = Random(123)
    total, exact = 0, 0
    for n in range(1, 9):
        for _ in range(75):
            rows = [(rand.randrange(1 << (n-i-1)) << (i+1), rand.randrange(2)) for i in range(n)]
            tests = [(rand.randrange(1 << n), rand.randrange(2)) for _ in range(3)]
            h, f = compare(rows, tests, [rand.randrange(16) for _ in rows], 4)
            total += h
            exact += f
    print('600 random systems, all weighted entries exact, witnesses/hittable', total, exact)
    # Shared predecessor cancels when both later flags fire.
    for z in product(range(4), repeat=3):
        compare([(6, 0), (0, 1), (0, 1)], [(1, 0), (6, 1)], z, 2)
    # The unique nonzero target requires all n controls.
    n = 192
    rows = [(2 << i, 0) for i in range(n-1)] + [(0, 1)]
    assert find(rows, [(1, 0)], lambda _: 2) == (1 << n)-1
    assert find(rows, [(1, 0)], lambda _: 0) is None
    assert find([], []) == 0 and find([], [(0, 0)]) is None
    rows = [(((1 << n)-1) ^ ((2 << i)-1), rand.randrange(2)) for i in range(n)]
    # Fan-out from each earlier guard through all later variables.
    tests = [(rand.randrange(1 << n), rand.randrange(2)) for _ in range(5)]
    x = find(rows, tests, rand.getrandbits)
    assert x is not None and accepts(rows, tests, x)
    print('diamond 64 evaluations, chain and dense order', n, 'weight', x.bit_count())


def separated():
    # Same tails, columns, and selector values throughout. Exterior labels
    # affect both affine offsets. Compare direct response with the dot product.
    masks, columns = [6, 12, 8, 0], [(9, 0), (10, 0)]
    def value(s):
        rows = [(m, (s >> i) & 1) for i, m in enumerate(masks)]
        ev = Evaluation(rows, columns, [2, 3, 4, 7], 4)
        return [ev.out[i ^ (s >> 4)] for i in range(4)], ev.group.mul
    words = [value(i)[0] for i in range(64)]
    mul = value(0)[1]
    for a, b in product(range(64), repeat=2):
        dot = 0
        for u, v in zip(words[a], words[b]):
            dot ^= mul(u, v)
        assert words[a ^ b][0] == dot
    assert [words[i << 4] for i in range(4)] == [
        [int(j == i) for j in range(4)] for i in range(4)]
    print('4096 dot products and tight four-way equality')


def naive():
    for n in (2, 3):
        left, right = (1 << n)-1, ((1 << n)-1) << n
        tests = [(left, 0), (right, 0)]
        hits = 0
        for mask in range(1 << (n*n)):
            rows = [(left & -(2 << i) | ((mask >> (n*i)) & left) << n, 1)
                    for i in range(n)]
            rows.extend((right & -(2 << i), 1) for i in range(n, 2*n))
            result = [x for x in range(1 << (2*n)) if accepts(rows, tests, x)]
            assert bool(result) == (mask+1 < 1 << (n*n))
            hits += sum(x.bit_count() > 2 for x in result)
        print('two colors, side, instances, surplus words', n, 1 << (n*n), hits)
    assert accepts([(6, 1), (0, 1), (0, 1)], [(1, 0), (2, 0), (4, 0)], 7)


def edge_form(n, allowed):
    """One choice per color pair, one label equality per extra endpoint."""
    rows, tests, labels = [], [], [[] for _ in n]
    for i, j in combinations(range(len(n)), 2):
        edges = allowed[i, j]
        start = len(rows)
        block = ((1 << len(edges))-1) << start
        tests.append((block, 0))
        rows.extend((block & -(2 << t), 1) for t in range(start, start+len(edges)))
        for side, color in enumerate((i, j)):
            labels[color].append([
                sum(((e[side] >> b) & 1) << (start+h) for h, e in enumerate(edges))
                for b in range((n[color]-1).bit_length())])
    for copies in labels:
        for other in copies[1:]:
            tests.extend((a ^ b, 1) for a, b in zip(copies[0], other))
    return rows, tests


def colorful():
    pairs = list(combinations(range(3), 2))
    edges = list(product(range(2), repeat=2))
    yes = 0
    for m in range(1 << 12):
        allowed = {p: [e for j, e in enumerate(edges) if m >> (4*h+j) & 1]
                   for h, p in enumerate(pairs)}
        rows, tests = edge_form([2]*3, allowed)
        assert len(tests) == 6
        count = sum(all((v[i], v[j]) in allowed[i, j] for i, j in pairs)
                    for v in product(range(2), repeat=3))
        assert sum(accepts(rows, tests, x) for x in range(1 << len(rows))) == count
        yes += bool(count)
    complete = {p: edges for p in pairs}
    rows, tests = edge_form([2]*3, complete)
    assert find(rows, tests, Random(123).getrandbits) is not None
    print('all 4096 three-color six-test encodings, yes', yes)


def shared_controls():
    from branch_readouts_on_shared_guard_directions import branches, solve
    from check_the_tail_rank_on_two_towers_of_ordered_flags import towers
    from two_affine_guards_and_a_single_readout import legal
    rand = Random(81)
    for _ in range(64):
        n = 7
        rows = []
        for i in range(n):
            masks = range(2 << i, 1 << n, 2 << i)
            rows.append([(m, rand.randrange(2))
                         for m in rand.sample(masks, min(2, len(masks)))])
        parts = list(branches(rows, n))
        for x in range(1 << n):
            assert sum(accepts(s, e, x) for s, e in parts) == int(legal(x, rows))
    for broken in (False, True):
        rows, _ = towers(48, broken)
        x = solve(rows, [(15, 0)], 2, rand.getrandbits)
        assert (x is None) == broken
        print('shared rank two, broken, weight', broken, None if x is None else x.bit_count())


if __name__ == '__main__':
    interpolation()
    separated()
    naive()
    colorful()
    shared_controls()
