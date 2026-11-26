"""Cross-check the acyclic moment basis and the embedded-tour reduction."""

from itertools import combinations, combinations_with_replacement, product
from random import Random


def monomials(n, k):
    return [sum(1 << i for i in inds) for d in range(min(n, k) + 1)
            for inds in combinations(range(n), d)]


def basis_insert(pivots, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in pivots:
            pivots[pivot] = vector
            return True
        vector ^= pivots[pivot]
    return False


def moments(s, masks):
    return sum(1 << j for j, mask in enumerate(masks) if s & mask == mask)


def guard(s, affine):
    mask, const = affine
    return ((s & mask).bit_count() & 1) ^ const


def acyclic_check(guards, k):
    n = len(guards)
    masks = monomials(n, k)
    samples = [0]
    for i in reversed(range(n)):
        candidates = samples + [s | (1 << i) for s in samples if guard(s, guards[i])]
        pivots = {}
        samples = [s for s in candidates if basis_insert(pivots, moments(s, masks))]
    for s in range(1 << n):
        if all(not (s >> i & 1) or guard(s, gs) for i, gs in enumerate(guards)):
            assert not basis_insert(pivots, moments(s, masks))



def calculus_check(guards, k, cap=None, target=None):
    """Ordinary PC (including powers), compared with all vanishing multilinears."""
    n = len(guards)
    if cap is None:
        cap = k + 1
    terms = [t for d in range(cap + 1) for t in combinations_with_replacement(range(n), d)]
    index = {t: j for j, t in enumerate(terms)}
    pivots = {}
    for i, (mask, const) in enumerate(guards):
        base = (1 ^ const) << index[(i,)]
        for j in range(i + 1, n):
            if mask >> j & 1:
                base ^= 1 << index[(i, j)]
        basis_insert(pivots, base)
        basis_insert(pivots, (1 << index[(i,)]) | (1 << index[(i, i)]))
    while True:
        dimension = len(pivots)
        # Leading pivots are in degree order. Rows whose pivot degree is < cap
        # span exactly the lower-degree part of this stage of the line space.
        lower = [value for j, value in pivots.items() if len(terms[j]) < cap]
        for row in lower:
            present = [t for j, t in enumerate(terms) if row >> j & 1]
            for i in range(n):
                multiplied = sum(1 << index[tuple(sorted(t + (i,)))] for t in present)
                basis_insert(pivots, multiplied)
        if len(pivots) == dimension:
            break
    if target is not None:
        return not basis_insert(pivots, 1 << index[target])
    reader_space = sum(1 << j for j, t in enumerate(terms) if len(t) <= k and len(set(t)) == len(t))
    quotient = {}
    for row in pivots.values():
        basis_insert(quotient, row & ~reader_space)
    derived_dimension = len(pivots) - len(quotient)
    masks = monomials(n, k)
    evaluations = {}
    for s in range(1 << n):
        if all(not (s >> i & 1) or guard(s, gs) for i, gs in enumerate(guards)):
            basis_insert(evaluations, moments(s, masks))
    assert derived_dimension == len(masks) - len(evaluations)

def xor(values):
    answer = 0
    for v in values:
        answer ^= v
    return answer


def enumerate_flows(word, labels):
    m = len(word)
    ends = list(zip(word, word[1:] + word[:1]))
    targets = set()
    for bits in product((0, 1), repeat=m):
        div = [0] * len(set(word))
        for (tail, head), flow in zip(ends, bits):
            div[tail] += flow
            div[head] -= flow
        if not any(div):
            targets.add(xor(w for w, f in zip(labels, bits) if f))
    return targets


def face_pairs(word, rotations):
    """Dart 2e points in arc e's direction, 2e+1 in its reverse."""
    successor = {}
    for rotation in rotations:
        successor.update(zip(rotation, rotation[1:] + rotation[:1]))
    faces = {}
    count = 0
    for start in range(2 * len(word)):
        if start not in faces:
            dart = start
            while dart not in faces:
                faces[dart] = count
                dart = successor[dart ^ 1]
            count += 1
    return [(faces[2 * e], faces[2 * e + 1]) for e in range(len(word))], count


def take_tree(pairs, available, count):
    parent = list(range(count))
    def root(v):
        while parent[v] != v:
            v = parent[v]
        return v
    chosen = []
    for e in available:
        a, b = map(root, pairs[e])
        if a != b:
            parent[a] = b
            chosen.append(e)
    assert len(chosen) == count - 1
    return chosen


def residual(pairs, tree, extra, values, n):
    retained = set(tree)
    flow = [0] * len(pairs)
    div = [0] * n
    for e, val in zip(extra, values):
        flow[e] = val
        a, b = pairs[e]
        div[a] += val
        div[b] -= val
    while retained:
        for v in range(n):
            incident = [e for e in retained if v in pairs[e]]
            if len(incident) != 1:
                continue
            e, = incident
            a, b = pairs[e]
            flow[e] = -div[v] if a == v else div[v]
            div[a] += flow[e]
            div[b] -= flow[e]
            retained.remove(e)
            break
    assert not any(div)
    return flow


def threshold_targets(dual, flow, labels, face_count, k):
    q = face_count
    # Node zero stands for a forced true antecedent; node one is forced false.
    node_count = 2 + q * 2 * q
    def node(face, t):
        if t <= -q:
            return 0
        if t > q:
            return 1
        return 2 + face * 2 * q + (t + q - 1)
    reach = [1 << i for i in range(node_count)]
    def imply(a, b):
        reach[a] |= 1 << b
    for i in range(q):
        for t in range(-q + 1, q + 1):
            imply(node(i, t), node(i, t - 1))
    for t in range(-q + 1, q + 1):
        if t <= 0:
            imply(0, node(0, t))
        else:
            imply(node(0, t), 1)
    for (left, right), val in zip(dual, flow):
        for t in range(-q, q + 1):
            imply(node(right, t), node(left, t - val))
            imply(node(left, t), node(right, t + val - 1))
    for j in range(node_count):
        for i in range(node_count):
            if reach[i] >> j & 1:
                reach[i] |= reach[j]
    if reach[0] & 2:
        return set()
    choices = sorted({r | reach[0] for r in reach[2:] if not r & 2} - {reach[0]})
    targets = set()
    for size in range(min(k, len(choices)) + 1):
        for generators in combinations(choices, size):
            selected = reach[0]
            for closure in generators:
                selected |= closure
            height = [-q + sum(selected >> node(i, t) & 1 for t in range(-q + 1, q + 1))
                      for i in range(q)]
            bits = [val + height[left] - height[right] for val, (left, right) in zip(flow, dual)]
            assert all(val in (0, 1) for val in bits)
            targets.add(xor(w for w, val in zip(labels, bits) if val))
    return targets


def embedded_targets(word, rotations, labels, k):
    ends = list(zip(word, word[1:] + word[:1]))
    n = len(set(word))
    m = len(ends)
    dual, q = face_pairs(word, rotations)
    tree = take_tree(ends, range(m), n)
    cotree = take_tree(dual, sorted(set(range(m)) - set(tree)), q)
    extra = sorted(set(range(m)) - set(tree) - set(cotree))
    targets = set()
    for values in product(range(-2 * q - 1, 2 * q + 2), repeat=len(extra)):
        flow = residual(ends, tree, extra, values, n)
        targets |= threshold_targets(dual, flow, labels, q, k)
    return targets, len(extra) // 2


def circle_check(word, weights):
    n = len(weights)
    positions = [[t for t, u in enumerate(word) if u == v] for v in range(n)]
    crossing = [sum(1 << v for v, (x, y) in enumerate(positions)
                    if (a < x < b) != (a < y < b)) for a, b in positions]
    marks = [0] * len(word)
    for (a, _), w in zip(positions, weights):
        marks[a] = w
    labels = [a ^ b for a, b in zip(marks, marks[1:] + marks[:1])]
    targets = {xor(weights[i] for i in range(n) if s >> i & 1) for s in range(1 << n)
               if all(not (s >> i & 1) or (s & crossing[i]).bit_count() % 2 == 0
                      for i in range(n))}
    assert targets == enumerate_flows(word, labels)


def main():
    rng = Random(41019)
    for n in range(1, 8):
        for _ in range(8):
            guards = [(rng.getrandbits(n) & ~((2 << i) - 1), rng.randrange(2)) for i in range(n)]
            for k in range(4):
                acyclic_check(guards, k)
    pc_rng = Random(12345)
    for _ in range(12):
        guards = [(pc_rng.getrandbits(4) & ~((2 << i) - 1), pc_rng.randrange(2)) for i in range(4)]
        for k in (1, 2, 3):
            calculus_check(guards, k)
    for k in (2, 3, 4):
        # Active selectors impose a minimally inconsistent system of k parities.
        sinks = [1 << (k + i) for i in range(k - 1)]
        guards = [(sink, 1) for sink in sinks] + [(sum(sinks), 0)] + [(0, 1)] * (k - 1)
        target = tuple(range(k))
        assert not calculus_check(guards, k, cap=k, target=target)
        assert calculus_check(guards, k, cap=k + 1, target=target)
    for n in range(1, 6):
        for _ in range(12):
            word = list(range(n)) * 2
            rng.shuffle(word)
            circle_check(word, [rng.randrange(8) for _ in range(n)])
    genera = {}
    for word in ([0, 0], [0, 1, 0, 1], [0, 0, 1, 1], [0, 1, 2, 0, 1, 2]):
        n = len(set(word))
        darts = [[] for _ in range(n)]
        for e, (a, b) in enumerate(zip(word, word[1:] + word[:1])):
            darts[a].append(2 * e)
            darts[b].append(2 * e + 1)
        for _ in range(6):
            for rotation in darts:
                rng.shuffle(rotation)
            labels = [rng.randrange(8) for _ in word]
            # Bound the exhaustive homology calculation in this finite check.
            _, q = face_pairs(word, darts)
            if (2 - n + len(word) - q) // 2 > 1:
                continue
            targets, g = embedded_targets(word, darts, labels, 3)
            assert targets == enumerate_flows(word, labels)
            genera[g] = genera.get(g, 0) + 1
    assert set(genera) == {0, 1}
    print(f'224 acyclic moment spans, 36 PC closures, 3 exact product degrees, 60 circle readouts, embedded readouts by genus {genera}')


if __name__ == '__main__':
    main()
