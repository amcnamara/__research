"""Direct finite checks for WP-TWO, WP-REV, and WP-CUT. Standard library only."""

from itertools import permutations
from random import Random


def matrix_apply(columns, state):
    result = 0
    for j, column in enumerate(columns):
        if state >> j & 1:
            result ^= column
    return result


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def program(formula):
    occurrences = [(k, literal) for k, clause in enumerate(formula)
                   for literal in clause]
    ident, mark, negative = (1, 2), (2, 2), (1, 0)
    layers = []
    for var in sorted({abs(lit) for _, lit in occurrences}):
        for sign in (1, -1):
            for bit, (_, lit) in enumerate(occurrences):
                if lit == sign * var:
                    layers.append((bit, ident, mark if sign == 1 else negative))
        layers.append((-1, (1, 1), (1, 1)))
    for k in range(len(formula)):
        for bit, (clause, _) in enumerate(occurrences):
            if clause == k:
                layers.append((bit, ident, mark))
        layers.append((-1, (0, 1), (0, 1)))
    return occurrences, layers


def layer_at(layer, z):
    bit, a, b = layer
    return b if bit >= 0 and z >> bit & 1 else a


def bordered(layers, z):
    # Columns of the binary bordered matrix. The last row is the readout.
    endpoint = 2 * len(layers)
    border = endpoint + 2
    cols = [1 << j for j in range(border)]
    for k, layer in enumerate(layers):
        a, b = layer_at(layer, z)
        cols[2*k] ^= a << (2*k+2)
        cols[2*k+1] ^= b << (2*k+2)
    cols[endpoint] ^= 1 << border
    return cols + [1]


def gf_mul(a, b, modulus):
    r, q = 0, 1 << (modulus.bit_length()-1)
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= modulus
    return r


def gf4_completion(occ, layers):
    seen_clause, parity, ys = set(), {}, [0]*len(occ)
    for j, (clause, lit) in enumerate(occ):
        if clause not in seen_clause:
            seen_clause.add(clause)
            ys[j] = 1 ^ (3 if parity.get(lit, False) else 2)
            parity[lit] = not parity.get(lit, False)
    state = [1, 0]
    for bit, a, b in layers:
        y = ys[bit] if bit >= 0 else 0
        nxt = [0, 0]
        for i in range(2):
            for j in range(2):
                val = ((a[j] >> i) & 1) ^ gf_mul(y, ((a[j] ^ b[j]) >> i) & 1, 7)
                nxt[i] ^= gf_mul(val, state[j], 7)
        state = nxt
    assert state[0] and not state[1]


def ordinary_mixed(layers):
    ident, j, jinv = (1, 2), (2, 3), (3, 1)
    result = []
    for bit, a, b in layers:
        if bit < 0:
            result.append((bit, a, b))
        else:
            before, after = (ident, jinv) if b == (2, 2) else (j, j)
            result.extend([(-1, before, before), (bit, j, (3, 3)), (-1, after, after)])
    return result


def check_two(rng):
    formulas = [[(1,), (-1,)], [(1, 2, -1)], [(1, -2), (2,), (-1,)]]
    for _ in range(90):
        formulas.append([tuple(rng.choice((-1, 1)) * rng.randint(1, 4)
                               for _ in range(rng.randint(1, 3)))
                         for _ in range(rng.randint(1, 4))])
    counts = [0, 0, 0, 0]
    for formula in formulas:
        occ, layers = program(formula)
        mixed = ordinary_mixed(layers)
        gf4_completion(occ, layers)
        sat = any(all(any(bool(assignment >> (abs(lit)-1) & 1) == (lit > 0)
                          for lit in clause) for clause in formula)
                  for assignment in range(16))
        counts[0] += sat
        counts[1] += not sat
        zero = bordered(layers, 0)
        for j in range(len(occ)):
            assert sum(bit == j for bit, _, _ in layers) == 2
            assert rank(x ^ y for x, y in zip(zero, bordered(layers, 1 << j))) == 2
        has_witness = False
        for z in range(1 << len(occ)):
            state = 1
            for layer in layers:
                state = matrix_apply(layer_at(layer, z), state)
            live = state == 1
            chosen = [lit for bit, (_, lit) in enumerate(occ) if z >> bit & 1]
            expected = (all(-lit not in chosen for lit in chosen) and
                        all(any(clause == k and z >> j & 1
                                for j, (clause, _) in enumerate(occ))
                            for k in range(len(formula))))
            assert live == expected
            has_witness |= live
            counts[2] += 1
            if z < 16 or z == (1 << len(occ)) - 1:
                cols = bordered(layers, z)
                assert len(cols) - rank(cols) == int(not live)
                mixed_cols = bordered(mixed, z)
                assert len(mixed_cols) - rank(mixed_cols) == int(not live)
                counts[3] += 1
        assert has_witness == sat
    return counts


def add(d, a, c):
    value = (d.get(a, 0) + c) % 3
    if value:
        d[a] = value
    elif a in d:
        del d[a]


def character(mask, z):
    return (-1) ** ((mask & z).bit_count() % 2)


def eval_fourier(d, z):
    return sum(c * character(a, z) for a, c in d.items()) % 3


def perm_parameters(p):
    return (p[1] - p[0]) % 3, p[0]


def indicator(layers, start, targets):
    # Compose the affine transformations in reverse to expand each translated term once.
    suffix_sign, suffix_mask = 1, 0
    g = {}
    for a, p, q in reversed(layers):
        sign0, offset0 = perm_parameters(p)
        sign1, offset1 = perm_parameters(q)
        add(g, suffix_mask, 2 * (offset0 + offset1) * suffix_sign)
        add(g, suffix_mask ^ a, 2 * (offset0 - offset1) * suffix_sign)
        suffix_sign = suffix_sign * sign0 % 3
        if sign0 != sign1:
            suffix_mask ^= a
    add(g, suffix_mask, suffix_sign * start)
    d = {}
    for c in targets:
        shifted = dict(g)
        add(shifted, 0, -c)
        add(d, 0, 1)
        for a, x in shifted.items():
            for b, y in shifted.items():
                add(d, a ^ b, -x*y)
    return d


def witness(d, n):
    z = 0
    if not d:
        return None
    for i in range(n):
        for bit in (0, 1):
            restricted = {}
            for a, c in d.items():
                add(restricted, a & ~(1 << i), -c if bit and a >> i & 1 else c)
            if restricted:
                z |= bit << i
                d = restricted
                break
        else:
            raise AssertionError('nonzero function has two zero restrictions')
    return z


def check_rev(rng):
    perms = list(permutations(range(3)))
    counts = [0, 0, 0]
    for _ in range(250):
        n, m = rng.randint(1, 7), rng.randint(0, 24)
        layers = [(rng.randrange(1 << n), rng.choice(perms), rng.choice(perms))
                  for _ in range(m)]
        start = rng.randrange(3)
        targets = {j for j in range(3) if rng.randrange(2)}
        d = indicator(layers, start, targets)
        accepting = set()
        for z in range(1 << n):
            t = start
            for a, p, q in layers:
                t = (p if character(a, z) == 1 else q)[t]
            assert eval_fourier(d, z) == int(t in targets)
            if t in targets:
                accepting.add(z)
            counts[0] += 1
        guess = witness(d, n)
        assert guess in accepting if accepting else guess is None
        assert not d or len(d) * len(accepting) >= 1 << n
        counts[1] += bool(accepting)
        counts[2] += not accepting
    return counts


def span(generators):
    values = {0}
    for g in generators:
        values.update([v ^ g for v in values])
    return values


def basis_with_witness(pairs):
    pivots, result = {}, []
    for tensor, z in pairs:
        t = tensor
        while t:
            p = t.bit_length() - 1
            if p not in pivots:
                pivots[p] = t
                result.append((tensor, z))
                break
            t ^= pivots[p]
    return result


def cut_solve(layers, n, tree):
    # Small-instance implementation enumerates dual spaces and global witness lifts
    # to ground-check the boundary and tensor recurrence. The proof uses elimination.
    all_z = range(1 << n)
    sites = set(range(len(layers)))

    def subtree(node):
        if isinstance(node, int):
            return {node}
        return subtree(node[0]) | subtree(node[1])

    def normals(a):
        return span(mask for i in a for mask, _ in layers[i])

    def signature(z, forms):
        return tuple((a & z).bit_count() % 2 for a in forms)

    def tensor(a, z):
        # Matrix entries are packed in column-major order; tensor is packed in
        # base-four index order over the consecutive fragment products.
        fragments = []
        for i in sorted(a):
            if i - 1 not in a:
                fragments.append((1, 2))
            entries = [c ^ ((mask & z).bit_count() % 2) for mask, c in layers[i]]
            columns = entries[0] + 2*entries[1], entries[2] + 2*entries[3]
            fragments[-1] = tuple(matrix_apply(columns, v) for v in fragments[-1])
        value = 1
        for u, v in fragments:
            new = 0
            for j in range(value.bit_length()):
                if value >> j & 1:
                    new |= (u + 4*v) << (4*j)
            value = new
        return value

    def solve(node):
        a = subtree(node)
        u = sorted(normals(a))
        d = sorted(set(u) & normals(sites - a))
        candidates = {}
        if isinstance(node, int):
            for z in all_z:
                candidates.setdefault(signature(z, d), []).append((tensor(a, z), z))
        else:
            left, right = node
            lforms, ltable = solve(left)
            rforms, rtable = solve(right)
            join = {(signature(z, lforms), signature(z, rforms)): z for z in all_z}
            for ls in ltable.values():
                for rs in rtable.values():
                    for _, x in ls:
                        for _, y in rs:
                            z = join.get((signature(x, lforms), signature(y, rforms)))
                            if z is not None:
                                candidates.setdefault(signature(z, d), []).append(
                                    (tensor(a, z), z))
        return u, {key: basis_with_witness(pairs) for key, pairs in candidates.items()}

    _, table = solve(tree)
    return next((z for entries in table.values() for t, z in entries if t & 1), None)


def check_cut(rng):
    counts = [0, 0]
    for trial in range(90):
        n, m = rng.randint(1, 4), rng.randint(2, 7)
        layers = [[(rng.randrange(1 << n), rng.randrange(2)) for _ in range(4)]
                  for _ in range(m)]
        if trial % 7 == 0:
            layers[rng.randrange(m)] = [(0, 0)] * 4
        nodes = list(range(m))
        rng.shuffle(nodes)
        while len(nodes) > 1:
            k = rng.randrange(len(nodes) - 1)
            nodes[k:k+2] = [(nodes[k], nodes[k+1])]
        guess = cut_solve(layers, n, nodes[0])
        accepted = set()
        for z in range(1 << n):
            state = 1
            for layer in layers:
                a, b, c, d = [v ^ ((mask & z).bit_count() % 2) for mask, v in layer]
                state = matrix_apply((a + 2*b, c + 2*d), state)
            if state & 1:
                accepted.add(z)
        assert guess in accepted if accepted else guess is None
        counts[bool(accepted)] += 1
    return counts


def test_hitting(rng):
    # Use coordinate dot products in place of the trace pairing; the two
    # nondegenerate pairings give the identical set as the second index varies.
    irreducibles = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67}
    count = 0
    for _ in range(100):
        n = rng.randint(1, 4)
        support = rng.sample(range(1 << n), rng.randint(1, 1 << n))
        d = {a: rng.choice((1, 2)) for a in support}
        bits = max(1, ((n-1)*(len(d)-1)).bit_length())
        modulus = irreducibles[bits]
        q = 1 << bits
        found = False
        for t in range(q):
            powers = [1]
            for j in range(1, n):
                powers.append(gf_mul(powers[-1], t, modulus))
            for u in range(q):
                z = sum(((u & power).bit_count() % 2) << j for j, power in enumerate(powers))
                count += 1
                if eval_fourier(d, z):
                    found = True
                    break
            if found:
                break
        assert found
    return count


def test_three(rng):
    # Instructions are represented as an active-on-value elementary row addition.
    def conj(x, y):
        return list(reversed(y)) + list(reversed(x)) + y + x

    def compile_node(tree, i, k):
        op = tree[0]
        if op == 'lit':
            return [(tree[1], tree[2], i, k)]
        if op == 'not':
            return compile_node(tree[1], i, k) + [(-1, 1, i, k)]
        j = 3-i-k
        return conj(compile_node(tree[1], i, j), compile_node(tree[2], j, k))

    def truth(tree, z):
        if tree[0] == 'lit':
            return (z >> tree[1] & 1) == tree[2]
        if tree[0] == 'not':
            return not truth(tree[1], z)
        return truth(tree[1], z) and truth(tree[2], z)

    count = 0
    for _ in range(70):
        nodes = [('lit', rng.randrange(4), rng.randrange(2)) for _ in range(7)]
        while len(nodes) > 1:
            a, b = nodes.pop(0), nodes.pop(0)
            nodes.append(('and', ('not', a) if rng.randrange(2) else a, b))
        ops = compile_node(nodes[0], 0, 2)
        for z in range(16):
            for initial in [1, 2, 4]:
                state = initial
                for bit, active, i, k in ops:
                    if bit < 0 or z >> bit & 1 == active:
                        state ^= (state >> k & 1) << i
                assert state == (initial ^ int(initial == 4 and truth(nodes[0], z)))
                count += 1
    return count


def test_reset_clique():
    # Directly simulate affine permutations and rank-one reset on every graph
    # on four labels with three vertex slots.
    pairs = [(a, b) for a in range(4) for b in range(a)]
    checks = 0
    shift = (1, 2, 0)
    inverse_shift = (2, 0, 1)
    ident = (0, 1, 2)
    reflected = (0, 2, 1)
    for graph in range(1 << len(pairs)):
        edges = {pair for j, pair in enumerate(pairs) if graph >> j & 1}
        values = [int(tuple(sorted((x & 3, x >> 2), reverse=True)) in edges)
                  for x in range(16)]
        fourier = {a: sum(y * character(a, x) for x, y in enumerate(values)) % 3
                   for a in range(16)}  # Division by 16 is the identity mod 3.
        program = []
        for first, second in [(0, 1), (0, 2), (1, 2)]:
            for a, c in fourier.items():
                if c:
                    mask = (a & 3) << (2*first) | (a >> 2) << (2*second)
                    op = shift if c == 1 else inverse_shift
                    program.extend([(mask, ident, reflected), (0, op, op),
                                    (mask, ident, reflected)])
            program.append(None)
        for z in range(64):
            state = 0
            for inst in program:
                if inst is None:
                    if state == 0:
                        state = None
                        break
                    state = 0
                else:
                    mask, p, q = inst
                    state = (p if character(mask, z) == 1 else q)[state]
            labels = [z >> k & 3 for k in (0, 2, 4)]
            truth = all(tuple(sorted((labels[i], labels[j]), reverse=True)) in edges
                        for i, j in [(0, 1), (0, 2), (1, 2)])
            assert (state is not None) == truth
            checks += 1
    return checks


if __name__ == '__main__':
    seed = Random(670451)
    print('WP-TWO yes, no, marks, bordered ranks:', *check_two(seed))
    print('WP-REV points, yes, no:', *check_rev(seed))
    print('WP-CUT no, yes:', *check_cut(seed))
    print('WP-REV hitting points tested:', test_hitting(seed))
    print('WP-THREE basis-vector evaluations:', test_three(seed))
    print('WP-REV reset clique evaluations:', test_reset_clique())
