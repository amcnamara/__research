"""Exact finite controls for shared 2-group transporters on nonlinear labels."""

from collections import Counter, defaultdict
from itertools import product


def encode(x):
    return x ^ ((((x & 1) * ((x >> 1) & 1))) << 2)


def rref(rows, n):
    rows = list(rows)
    rank = 0
    pivots = []
    for j in range(n):
        found = next((i for i in range(rank, len(rows)) if rows[i] >> j & 1), None)
        if found is None:
            continue
        rows[rank], rows[found] = rows[found], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i] >> j & 1:
                rows[i] ^= rows[rank]
        pivots.append(j)
        rank += 1
    return rows[:rank], pivots


def lincomb(basis, coeff):
    return tuple(sum((coeff >> j & 1)*col[i] for j, col in enumerate(basis))
                 for i in range(len(basis)))


def new_basis(basis, kernel):
    d = len(basis)
    rows, pivots = rref(kernel, d)
    cols = [lincomb(basis, row) for row in rows]
    cols += [tuple(2*x for x in basis[j]) for j in range(d) if j not in pivots]
    return cols


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def negative(a):
    return tuple(-x for x in a)


def action(matrix, t, label):
    return tuple(encode((encode(u)+sum(c*x for c, x in zip(row, t))) % 8)
                 for u, row in zip(label, matrix))


def base_for(matrix):
    return tuple(encode((2*j+3) % 8) for j in range(len(matrix)))


def walsh_kernel(labels):
    """Sum conditional fiber Walsh probabilities; numerators are all exact."""
    n = len(labels)
    by_label = defaultdict(list)
    for i, y in enumerate(labels):
        by_label[y].append(i)
    nums = [sum(sum(1-2*((i & w).bit_count() % 2) for i in family)**2
                for family in by_label.values()) for w in range(n)]
    assert sum(nums) == n*n
    samples = [w for w in range(n) if nums[w]]
    # Return uniformity separately: a NO transcript need not be a coset observable.
    kernel = [u for u in range(n) if all(not ((w & u).bit_count() % 2) for w in samples)]
    return kernel, len(set(nums[w] for w in samples)) == 1, len(samples)


def coset(basis, center, modulus):
    d = len(basis)
    return {tuple((center[i]+sum(c*b[i] for c, b in zip(cs, basis))) % modulus
                  for i in range(d)) for cs in product(range(modulus), repeat=d)}


def learned_targets(matrices, targets, audit=True):
    d = len(matrices[0][0])
    zero = (0,)*d
    t = zero
    basis = [tuple(int(i == j) for i in range(d)) for j in range(d)]
    todo = list(range(len(matrices)))
    history = []
    whole = list(product(range(8), repeat=d))
    direct = set(whole)
    while todo:
        e = next((i for i in todo if all(action(matrices[i], add(v, v), base_for(matrices[i]))
                                         == base_for(matrices[i]) for v in basis)), None)
        if e is None:
            return None, history, "ineligible"
        todo.remove(e)
        mat = matrices[e]
        x = base_for(mat)
        dest = action(mat, negative(t), targets[e])
        f = [action(mat, lincomb(basis, mask >> 1), dest if mask & 1 else x)
             for mask in range(1 << (d+1))]
        kernel, uniform, size = walsh_kernel(f)
        choice = next((mask >> 1 for mask in kernel if mask & 1), None)
        if choice is None:
            return None, history, "missing correction"
        t = add(t, lincomb(basis, choice))
        kernel0 = [mask >> 1 for mask in kernel if not mask & 1]
        basis = new_basis(basis, kernel0)
        direct = {w for w in direct if action(mat, w, x) == targets[e]}
        if audit:
            assert direct and uniform
            assert direct == coset(basis, t, 8)
            s = next(iter(direct))
            translated = {tuple((a-b) % 8 for a, b in zip(w, s)) for w in direct}
            assert translated == coset(basis, zero, 8)
        history.append((e, size))
    return tuple(x % 8 for x in t), history, "solved"


class Packets:
    """Straight-line two-input proper gates acting on the two old residues."""
    def __init__(self):
        self.gates = []
        self.zero = 6
        self.one = 7

    def gate(self, a, b, truth):
        if a == b:
            # Eliminate a repeated operand with its one-variable truth table.
            lo, hi = truth & 1, (truth >> 3) & 1
            if lo == hi:
                return self.one if lo else self.zero
            if not lo:
                return a
            b = self.one if a != self.one else self.zero
            truth = 3
        out = 8+len(self.gates)
        assert a != b and a != out and b != out
        self.gates.append((a, b, truth))
        return out

    def add3(self, a, b):
        carry = self.zero
        result = []
        for x, y in zip(a, b):
            pair = self.gate(x, y, 6)
            result.append(self.gate(pair, carry, 6))
            carry = self.gate(self.gate(x, y, 8), self.gate(pair, carry, 8), 6)
        return result

    def emit(self, matrix):
        output = []
        for j, row in enumerate(matrix):
            offset = (2*j+3) % 8
            total = [self.one if offset >> i & 1 else self.zero for i in range(3)]
            for h, c in enumerate(row):
                term = [3*h+i for i in range(3)]
                for _ in range(c % 8):
                    total = self.add3(total, term)
            total[2] = self.gate(total[2], self.gate(total[0], total[1], 8), 6)
            output.append(total)
        return output

    def evaluate(self, t):
        bits = [t[j] >> i & 1 for j in range(2) for i in range(3)]+[0, 1]
        for a, b, truth in self.gates:
            k = 2*bits[a]+bits[b]
            value = truth >> k & 1
            assert sum(k == row and value != (truth >> row & 1) for row in range(4)) == 0
            assert sum(k == row and (1-value) != (truth >> row & 1) for row in range(4)) == 1
            bits.append(value)
        return bits


def target_control():
    matrices = [((1, 2), (2, 1)), ((2, 2), (0, 2)), ((4, 4),), ((4, 0),)]
    circuit = Packets()
    ends = [circuit.emit(mat) for mat in matrices]
    traces = Counter()
    def joint_law(points):
        return Counter(tuple(action(mat, t, p) for mat, p in zip(matrices, points))
                       for t in product(range(8), repeat=2))
    reference = joint_law([base_for(mat) for mat in matrices])
    for t in product(range(8), repeat=2):
        targets = [action(mat, t, base_for(mat)) for mat in matrices]
        assert joint_law(targets) == reference
        bits = circuit.evaluate(t)
        actual = [tuple(sum(bits[k] << j for j, k in enumerate(out)) for out in labels)
                  for labels in ends]
        assert actual == targets
        found, history, status = learned_targets(matrices, targets)
        assert status == "solved" and found == t
        traces[tuple(history)] += 1
    assert traces == {((2, 2), (3, 2), (1, 4), (0, 4)): 64}
    # A contradictory intermediate row and a valid but initially high-order single row.
    tgt = [action(mat, (5, 3), base_for(mat)) for mat in matrices]
    tgt[2] = action(matrices[2], (1, 0), tgt[2])
    assert learned_targets(matrices, tgt, audit=False)[0] is None
    conflicting = joint_law(tgt)
    assert not (reference.keys() & conflicting.keys())
    for j in range(len(matrices)):
        left = Counter()
        right = Counter()
        for tup, count in reference.items():
            left[tup[j]] += count
        for tup, count in conflicting.items():
            right[tup[j]] += count
        assert left == right
    assert learned_targets(matrices[:1], tgt[:1], audit=False)[2] == "ineligible"
    # Supply the missing doubled target ladder on the very same scrambled labels.
    mat = matrices[0]
    target = action(mat, (5, 3), base_for(mat))
    matrix_ladder, target_ladder = [mat], [target]
    for _ in range(2):
        matrix_ladder.append(tuple(tuple(2*a for a in row) for row in matrix_ladder[-1]))
        target_ladder.append(tuple(encode((2*encode(y)-encode(x)) % 8)
                                   for y, x in zip(target_ladder[-1], base_for(mat))))
    assert learned_targets(matrix_ladder, target_ladder)[0] == (5, 3)
    return len(circuit.gates), list(traces.items()), len(reference), len(conflicting)


def anf_degree(table, n):
    coeffs = [(table >> i) & 1 for i in range(1 << n)]
    for j in range(n):
        for k in range(1 << n):
            if k & (1 << j):
                coeffs[k] ^= coeffs[k ^ (1 << j)]
    return max((m.bit_count() for m, x in enumerate(coeffs) if x), default=0)


def scramble(w):
    return w ^ ((((w >> 1) & 1)*((w >> 2) & 1)) << 0)


def op(t, w):
    a = scramble(w)
    return scramble(((a % 4+t[0]) % 4) | ((((a >> 2)+t[1]) % 4) << 2))


def add_to_span(span, v):
    if v in span:
        return False
    span.update(x ^ v for x in list(span))
    return True


def feature_control():
    n = 4
    truth = lambda fn: sum(fn(j) << j for j in range(1 << n))
    pull = lambda z, t: truth(lambda j: (z >> op(t, j)) & 1)
    span = {0}
    initial = [(1 << (1 << n))-1]+[truth(lambda j: (j >> b) & 1) for b in range(n)]
    features = []
    for f in initial:
        if add_to_span(span, f):
            features.append(f)
    for f in features:
        for gen in ((1, 0), (0, 1)):
            z = pull(f, gen)
            if add_to_span(span, z):
                features.append(z)
    degrees = [anf_degree(z, n) for z in features]
    assert max(degrees) <= 4 and max(degrees) > 1
    flag, flags = [], {0}
    while flags != span:
        nxt = next(z for z in sorted(span-flags) if all(
            (pull(z, gen) ^ z) in flags for gen in ((1, 0), (0, 1))))
        add_to_span(flags, nxt)
        flag.append(nxt)
    x = 5
    for t0 in product(range(4), repeat=2):
        target = op(t0, x)
        t = (0, 0)
        basis = [(1, 0), (0, 1)]
        for idx, f in enumerate(flag):
            src = f >> x & 1
            need = src ^ (f >> op(negative(t), target) & 1)
            bits = sum(((f >> op(col, x) & 1) ^ src) << i for i, col in enumerate(basis))
            kernel = [c for c in range(4) if (bits & c).bit_count() % 2 == 0]
            corr = next(c for c in range(4) if (bits & c).bit_count() % 2 == need)
            t = add(t, lincomb(basis, corr))
            basis = new_basis(basis, kernel)
            expected = {z for z in product(range(4), repeat=2) if all(
                (f0 >> op(z, x) & 1) == (f0 >> target & 1) for f0 in flag[:idx+1])}
            assert coset(basis, t, 4) == expected
        assert tuple(v % 4 for v in t) == t0
    return len(flag), degrees, len(flag)*16


if __name__ == "__main__":
    print("native packets, greedy (row, Fourier support) histories, disjoint NO orbit sizes",
          target_control())
    print("separating flag rank, basis ANF degrees, exact prefix cosets", feature_control())
