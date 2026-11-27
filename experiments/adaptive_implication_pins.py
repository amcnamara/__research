"""Exact controls for adaptive literal pins and fractional implication-chain covers."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


def sat_queries(n, binary):
    @lru_cache(None)
    def possible(pins):
        return two_sat(n, binary + tuple((s, s) for s in pins)) is not None

    return possible


def replacement(possible, row, pins=()):
    for i in range(3):
        corner = tuple(s if k == i else -s for k, s in enumerate(row))
        if not possible(pins + corner):
            return row[:i] + row[i + 1:]
    return None


def clean(n, binary, rows, pending):
    pending = list(pending)
    while True:
        possible = sat_queries(n, binary)
        if not possible(()):
            return None, ()
        for j in pending:
            pair = replacement(possible, rows[j])
            if pair:
                binary += (pair,)
                pending.remove(j)
                break
        else:
            return binary, tuple(pending)


def implication_order(n, binary, rows, pending):
    possible = sat_queries(n, binary)
    free = [s for i in range(1, n + 1) for s in (i, -i)
            if possible((s,)) and possible((-s,))]
    upper = {s: {t for t in free if not possible((s, -t))} for s in free}
    reps = []
    for s in free:
        if not any(s in upper[t] and t in upper[s] for t in reps):
            reps.append(s)
    reps.sort(key=lambda s: -len(upper[s]))
    pred = {s: [t for t in reps if s != t and s in upper[t]] for s in reps}
    serves = {s: {j for j in pending if all(
        replacement(possible, rows[j], (u,)) for u in (s, -s))}
        for s in reps}
    for s in reps:
        for t in pred[s]:
            for u in pred[t]:
                assert serves[s] & serves[u] <= serves[t]
    return reps, pred, serves


def longest_chain(order, pending):
    reps, pred, serves = order
    pending = set(pending)
    paths = {0: (0, ())}
    for q in reps:
        best, chain = max((paths[p][0] + len((serves[q] - serves.get(p, set())) & pending),
                           paths[p][1]) for p in [0] + pred[q])
        paths[q] = best, chain + (q,)
    score, chain = max(paths.values())
    assert score == len(set().union(*(serves[s] for s in chain)) & pending)
    return score, chain


def truth(word, s):
    return bool(word & 1 << (abs(s) - 1)) == (s > 0)


def satisfies(word, clauses):
    return all(any(truth(word, s) for s in row) for row in clauses)


def full_tree(n, binary, rows, enumerate_leaves=False):
    """Use the initial flow graph throughout. Return depth, leaves and tiny leaf words."""
    initial, residual = clean(n, binary, rows, range(len(rows)))
    if initial is None:
        return 0, 1, set()
    order = implication_order(n, initial, rows, residual)
    reps, pred, serves = order
    if len(reps) <= 10:
        # Independently enumerate every chain and its set of distinct covered rows.
        brute = max((len(set().union(*(serves[s] for s in chain)))
                     for k in range(len(reps) + 1) for chain in combinations(reps, k)
                     if all(a in pred[b] for a, b in zip(chain, chain[1:]))), default=0)
        assert brute == longest_chain(order, residual)[0]

    def descend(background, pending):
        if background is None:
            return 0, 1, set()
        if not pending:
            model = two_sat(n, background)
            w = sum(1 << (i - 1) for i in model)
            assert satisfies(w, binary + rows)
            words = ({w for w in range(1 << n) if satisfies(w, background)}
                     if enumerate_leaves else {w})
            return 0, 1, words
        score, chain = longest_chain(order, pending)
        left = set(pending)
        count = 0
        for s in chain:
            assigned = left & serves[s]
            left -= assigned
            count += len(assigned)
            if 2 * count >= score:
                break
        assert score and assigned
        children = []
        for pin in (-s, s):
            augmented, unfinished = clean(n, background + ((pin, pin),), rows, pending)
            assert 2 * (len(pending) - len(unfinished)) >= score
            children.append(descend(augmented, unfinished))
        (d0, l0, w0), (d1, l1, w1) = children
        assert not w0 & w1
        return 1 + max(d0, d1), l0 + l1, w0 | w1

    return descend(initial, residual)


def chain_instance(m):
    # Number positions z,a,b,c consecutively within each quartet.
    binary = tuple(row for i in range(m) for row in
                   ((-(4*i+2), 4*i+1), (-(4*i+1), -(4*i+3))))
    binary += tuple((-(4*i+1), 4*i+5) for i in range(m - 1))
    rows = tuple((4*i+2, 4*i+3, 4*i+4) for i in range(m))
    return binary, rows


def check_thresholds():
    records = []
    triples = 0
    for m in (1, 2, 4, 8, 15):
        binary, rows = chain_instance(m)
        for i in range(m):
            base = sum(1 << (4*j+3) for j in range(m) if j != i)
            base += sum(1 << (4*j) for j in range(i+1, m))
            x, y, z = [base | (u << (4*i)) for u in (3, 4, 8)]
            assert all(satisfies(w, binary + rows) for w in (x, y, z))
            assert not satisfies((x & y) | (x & z) | (y & z), binary + rows)
            triples += 1
        depth, leaves, _ = full_tree(4*m, binary, rows)
        assert depth <= m.bit_length() and leaves <= 2 ** m.bit_length()
        records.append((m, depth, leaves))
    return triples, records


def check_small():
    rng = Random(29473)
    n = 5
    count_yes = 0
    total = 160
    for _ in range(total):
        def clause(k):
            return tuple(i * rng.choice((-1, 1)) for i in rng.sample(range(1, n+1), k))
        binary = tuple(clause(2) for _ in range(rng.randrange(10)))
        rows = tuple(clause(3) for _ in range(1, rng.randrange(3, 15)))
        words = full_tree(n, binary, rows, True)[2]
        assert words == {w for w in range(1 << n) if satisfies(w, binary + rows)}
        count_yes += bool(words)
    return count_yes, total - count_yes


def check_fractional():
    rows = tuple(combinations(range(1, 5), 3))
    order = implication_order(4, (), rows, range(4))
    reps, pred, serves = order
    assert all(not pred[s] for s in reps)
    assert all(len(serves[s]) == 3 for s in reps)
    assert all(sum(j in serves[s] for s in range(1, 5)) == 3 for j in range(4))
    assert min(k for k in range(5) for sites in combinations(range(1, 5), k)
               if len(set().union(*(serves[s] for s in sites))) == 4) == 2
    # Uniform mass 1/3 on each positive literal matches the counting lower bound 4/3.


def check_color_chains():
    rng = Random(4791)
    colors, size = 3, 4
    width = 2*size + 1
    switches = [tuple(c*width + i + 1 for i in range(size + 1)) for c in range(colors)]
    choices = [tuple(c*width + size + i + 2 for i in range(size)) for c in range(colors)]
    common = []
    rows = []
    for z, y in zip(switches, choices):
        common.extend([(-z[0], -z[0]), (z[-1], z[-1])])
        for p, q, pick in zip(z, z[1:], y):
            common.extend([(-p, q), (-pick, -p), (-pick, q)])
            rows.append((p, -q, pick))
    rows = tuple(rows)
    yes = 0
    for i in range(16):
        forbidden = {tuple(pair) for c, d in combinations(range(colors), 2)
                     for pair in product(choices[c], choices[d]) if rng.randrange(16) < i}
        binary = tuple(common) + tuple((-p, -q) for p, q in forbidden)
        n = colors * width
        initial, active = clean(n, binary, rows, range(len(rows)))
        if initial is not None:
            possible = sat_queries(n, initial)
            for j in active:
                left, right, _ = rows[j]
                assert all(replacement(possible, rows[j], (pin,)) for pin in (left, -left))
                assert all(possible((pin,)) for pin in (left, -left, right, -right))
            for z in switches:
                assert all(not possible((p, -q)) for p, q in combinations(z, 2))
        expected = any(not forbidden.intersection(combinations(picks, 2))
                       for picks in product(*choices))
        actual = bool(full_tree(n, binary, rows)[2])
        assert actual == expected
        yes += actual
    return yes, 16-yes


def check_prism():
    # Exhaust all pin supports on the cube. A consistent affine translate has
    # the same majority closure as its homogeneous cycle space.
    n = 8
    edges = [(4*z+i, 4*z+(i+1)%4) for z, i in product(range(2), range(4))]
    edges += [(i, 4+i) for i in range(4)]
    incident = [[j for j, e in enumerate(edges) if i in e] for i in range(n)]
    vertex_masks = [sum(1 << j for j in adj) for adj in incident]
    cycles = [w for w in range(1 << len(edges))
              if all(not ((w & adj).bit_count() % 2) for adj in vertex_masks)]
    assert len(cycles) == 32
    rows = tuple(tuple((j+1) * (-1 if s else 1) for j, s in zip(adj, bits))
                 for adj in incident for bits in product(range(2), repeat=3) if sum(bits) % 2)
    reps, pred, serves = implication_order(12, (), rows, range(len(rows)))
    assert not any(pred.values()) and all(len(serves[s]) == 8 for s in reps)
    assert all(sum(i in serves[s] for s in range(1, 13)) == 3 for i in range(len(rows)))
    minimum = len(edges)
    closed_count = 0
    for pins in range(1 << len(edges)):
        homogeneous = {w for w in cycles if not w & pins}
        closed = all(a & b in homogeneous for a, b in combinations(homogeneous, 2))
        if closed:
            minimum = min(minimum, pins.bit_count())
            closed_count += 1
    assert minimum == 3
    return 1 << len(edges), closed_count, minimum


if __name__ == "__main__":
    check_fractional()
    print("five-bit truth-table audits (YES, NO):", check_small())
    print("static majority triples; (rows, depth, leaves):", check_thresholds())
    print("three-color graph decisions (YES, NO):", check_color_chains())
    print("cube pin supports, majority-closed leaves, minimum pins:", check_prism())
