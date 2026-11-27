"""GF(2) polynomial consequences, stable pair selectors, and XOR fiber controls."""

from collections import Counter
from itertools import combinations, product

from rank_one_intertwiner_groups import basis, combine, kernel, reduce_word
from three_hole_augmentations import two_sat


def bits(value):
    while value:
        b = value & -value
        yield b.bit_length()-1
        value ^= b


class BooleanRing:
    def __init__(self, n, cap):
        self.n = n
        self.cap = cap
        self.mon = [sum(1 << i for i in subset)
                    for k in range(cap+1) for subset in combinations(range(n), k)]
        self.index = {m: j for j, m in enumerate(self.mon)}
        self.unit = 1
        self.x = [1 << self.index[1 << i] for i in range(n)]

    def multiply(self, a, b):
        out = 0
        for i in bits(a):
            for j in bits(b):
                mask = self.mon[i] | self.mon[j]
                out ^= 1 << self.index[mask]
        return out

    def false_indicator(self, lit):
        return self.x[abs(lit)-1] ^ (self.unit if lit > 0 else 0)

    def evaluations(self, w):
        return sum((m & w == m) << i for i, m in enumerate(self.mon))

    def identity_span(self, equations):
        indices_below = sum(m.bit_count() < self.cap for m in self.mon)
        pivots = basis(equations)
        while True:
            current = list(pivots.values())
            # High-degree cancellation can make combinations eligible even when
            # the particular vectors in the current basis cannot be multiplied.
            low = [combine(current, coeff) for coeff in kernel([v >> indices_below for v in current])]
            extension = [self.multiply(f, x) for f in low for x in self.x]
            new = basis(current + extension)
            if len(new) == len(current):
                return new
            pivots = new


def stable_space(ring, bank, ideal, selectors):
    space = list(basis(bank).values())
    width = len(ring.mon)
    while space:
        eligible = basis(space + list(ideal.values()))
        # Pack the different quotient obstructions into separate coordinate
        # ranges. Every remaining linear combination must kill all of them.
        images = [sum(reduce_word(ring.multiply(z, f), eligible) << (width*j)
                      for j, z in enumerate(selectors)) for f in space]
        ker = kernel(images)
        if len(ker) == len(space):
            break
        space = [combine(space, v) for v in ker]
    return space


def representatives(ring, space, ideal, selectors):
    # Solve W coefficients after reduction modulo the independent identity bank.
    pivots = {}
    for i, f in enumerate(space):
        value, pre = reduce_word(f, ideal), 1 << i
        while value:
            p = value.bit_length()-1
            if p not in pivots:
                pivots[p] = value, pre
                break
            v, c = pivots[p]
            value ^= v
            pre ^= c
    matrices = []
    for z in selectors:
        cols = []
        for f in space:
            value, coeff = reduce_word(ring.multiply(f, z), ideal), 0
            while value:
                v, c = pivots[value.bit_length()-1]
                value ^= v
                coeff ^= c
            cols.append(coeff)
            assert reduce_word(combine(space, coeff) ^ ring.multiply(f, z), ideal) == 0
        matrices.append(cols)
    return matrices


def act_left(u, columns):
    return sum(((u & column).bit_count() % 2) << j for j, column in enumerate(columns))


def joint_patterns(matrices, dim):
    prefixes = {(): [1 << i for i in range(dim)]} if dim else {}
    for cols in matrices:
        children = {}
        for pre, vectors in prefixes.items():
            for bit in (0, 1):
                images = [act_left(v, cols) ^ (v if bit else 0) for v in vectors]
                ker = kernel(images)
                if ker:
                    children[pre + (bit,)] = [combine(vectors, c) for c in ker]
        assert sum(map(len, children.values())) <= sum(map(len, prefixes.values())) <= dim
        prefixes = children
    return set(prefixes)


def sat_at(word, row):
    return any(bool(word & (1 << (abs(lit)-1))) == (lit > 0) for lit in row)


def control(n, rows, bank=None):
    ring = BooleanRing(n, 3)
    selectors = [ring.multiply(ring.false_indicator(a), ring.false_indicator(b))
                 for a, b, _ in rows]
    eqs = [ring.multiply(z, ring.false_indicator(c)) for z, (_, _, c) in zip(selectors, rows)]
    ideal = ring.identity_span(eqs)
    bank = [ring.unit, *ring.x] if bank is None else bank(ring)
    space = stable_space(ring, bank, ideal, selectors)
    # An invertible triangular basis change must give the same largest space.
    twisted = [bank[0], *[b ^ a for a, b in zip(bank, bank[1:])]]
    again = stable_space(ring, twisted, ideal, selectors)
    assert len(again) == len(space) and all(reduce_word(v, basis(again)) == 0 for v in space)
    mats = representatives(ring, space, ideal, selectors)
    patterns = joint_patterns(mats, len(space))
    solutions = [v for v in range(1 << n) if all(sat_at(v, row) for row in rows)]
    detected, actual_patterns = [], set()
    for word in solutions:
        at = ring.evaluations(word)
        assert all((p & at).bit_count() % 2 == 0 for p in ideal.values())
        ev = sum(((v & at).bit_count() % 2) << j for j, v in enumerate(space))
        pat = tuple((z & at).bit_count() % 2 for z in selectors)
        assert all(act_left(ev, m) == (ev if flag else 0) for m, flag in zip(mats, pat))
        if ev:
            detected.append(word)
            actual_patterns.add(pat)
    assert actual_patterns <= patterns
    # Exhaust the entire dual space independently for this tiny bank.
    brute = set()
    for u in range(1, 1 << len(space)):
        images = [act_left(u, m) for m in mats]
        if all(v in (0, u) for v in images):
            brute.add(tuple(int(v == u) for v in images))
    assert patterns == brute
    found = []
    for pat in patterns:
        pairs = [(row[0], row[2] if flag else row[1]) for row, flag in zip(rows, pat)]
        model = two_sat(n, pairs)
        if model is not None:
            word = sum(1 << (i-1) for i in model)
            assert word in solutions
            found.append(word)
    assert not detected or found
    return ring, ideal, space, len(solutions), len(detected), len(patterns), set(found)


def chain(no):
    n = 6  # Four thresholds and two shared external ports.
    rows = []

    def binary(a, b):
        nonlocal n
        n += 1
        rows.extend(((a, b, n), (a, b, -n)))

    for i in range(1, 4):
        binary(-i, i+1)
    binary(-5, 6)
    # A boundary activates each switch between consecutive thresholds, as
    # well as the all-zero and all-one possibilities.
    pairs = [(3, 4), (1, -2), (2, -3), (3, -4), (-1, -2)]
    for j, (a, b) in enumerate(pairs):
        rows.append((a, b, 5))
        if no or j != 2:
            rows.append((a, b, -6))
    return n, rows


def stable_checks():
    results = []
    for no in (False, True):
        n, rows = chain(no)
        ring, ideal, space, count, detected, n_patterns, found = control(n, rows)
        assert not reduce_word(1, basis(space))
        assert all(not reduce_word(x, basis(space)) for x in ring.x[:4])
        for i, j in combinations(range(4), 2):
            assert not reduce_word(ring.multiply(ring.x[i], ring.x[j]) ^ ring.x[i], ideal)
        if no:
            assert not count and not found
        else:
            assert count == detected and count > len(space) and found
        results.append((len(ideal), len(space), count, n_patterns))
    # All five threshold cuts survive in this version. The affine bank
    # contracts strictly, and one algebraic pattern has no binary solution.
    n, rows = chain(False)
    _, ideal, space, count, detected, patterns, found = control(n, [r for r in rows if r[2] != -6])
    assert len(space) < n+1 and count == detected == 80 and patterns == 6 and len(found) == 5
    results.append((len(ideal), len(space), count, patterns))
    # Stable without the constant, with actual detection; or a zero stable
    # subspace on exactly the same satisfiable clause.
    clause = [(-1, -2, 3)]
    _, _, space, _, detected, _, _ = control(3, clause, lambda r: [1 ^ r.x[0]])
    assert len(space) == 1 and detected == 4 and space != [1]
    _, _, space, count, detected, _, _ = control(3, clause, lambda r: [r.x[2]])
    assert not space and count == 7 and not detected
    # Direct oracle for maximality: check all lines/planes/the full 3D bank.
    ring = BooleanRing(3, 3)
    z = ring.multiply(ring.x[0], ring.x[1])
    ideal = ring.identity_span([ring.multiply(z, 1 ^ ring.x[2])])
    bank = [1, ring.x[0], ring.x[2]]
    stable = basis(stable_space(ring, bank, ideal, [z]))
    all_vectors = [combine(bank, i) for i in range(1 << len(bank))]
    checked = 0
    seen = set()
    for generators in product(all_vectors, repeat=len(bank)):
        subspace = basis(generators)
        actual = frozenset(v for v in all_vectors if not reduce_word(v, subspace))
        if actual in seen:
            continue
        seen.add(actual)
        joined = basis(list(subspace.values()) + list(ideal.values()))
        if all(not reduce_word(ring.multiply(z, f), joined) for f in subspace.values()):
            assert all(not reduce_word(f, stable) for f in actual)
        checked += 1
    assert checked == 16
    return results, checked


def codeword(x, u):
    return x | (u << 1) | ((x ^ u) << 2)


def signatures(forbidden, pairs, x):
    return [tuple(int(((codeword(x, u) ^ f) & pair) == 0) for f, pair in zip(forbidden, pairs))
            for u in range(2)]


def xor_controls():
    forbidden = [f for f in range(8) if f.bit_count() % 2]
    histogram = Counter()
    for pairs in product((3, 5, 6), repeat=4):
        active = []
        for x in range(2):
            sig = signatures(forbidden, pairs, x)
            for j, (f, pair) in enumerate(zip(forbidden, pairs)):
                target = (f & 1) ^ int(not pair & 1)
                assert (sig[0][j] != sig[1][j]) == (x == target)
            active.append(sig[0] != sig[1])
        assert any(active)
        center = active.index(False) if not all(active) else 0
        assert all((x != center) <= active[x] for x in range(2))
        histogram[tuple(active)] += 1
    assert histogram == {(True, True): 73, (True, False): 4, (False, True): 4}

    # Intersections of selector events at k independently active attachments.
    # Truth-table products actually isolate the target. Its full-degree ANF
    # coefficient is the parity of all evaluations.
    k = 4
    arrays = [(3, 5, 6, 5), (6, 3, 5, 6), (3,)*4, (6,)*4]
    coordinates = []
    for pairs in arrays:
        a, b = signatures(forbidden, pairs, 0)
        j = next(i for i in range(4) if a[i] != b[i])
        coordinates.append((a[j], b[j]))
    terms = [m for m in range(1 << k) if m.bit_count() <= 2]
    mon_tables = [sum((u & m == m) << u for u in range(1 << k)) for m in terms]
    support_min = 1 << k
    isolations = 0
    for code in range(1, 1 << len(terms)):
        values = combine(mon_tables, code)
        support_min = min(support_min, values.bit_count())
        for target in bits(values):
            restricted = values
            for i, bits_at in enumerate(coordinates):
                keep = sum((bits_at[u >> i & 1] == bits_at[target >> i & 1]) << u
                           for u in range(1 << k))
                restricted &= keep
            assert restricted == 1 << target and restricted.bit_count() % 2
            isolations += 1
    assert support_min == 1 << (k-2)
    return histogram, support_min, isolations


def repeated_center_checks():
    forbidden = [f for f in range(8) if f.bit_count() % 2]
    orientations = set()
    for pairs in product((3, 5, 6), repeat=4):
        active = tuple(signatures(forbidden, pairs, x)[0] != signatures(forbidden, pairs, x)[1]
                       for x in range(2))
        center = 0 if active[0] == active[1] else int(active[0])
        orientations.add((center, active))
    checked = 0
    for old in product(range(2), repeat=2):
        for choices in product(orientations, repeat=6):
            errors = varying = 0
            for j, w in enumerate(old):
                cloud = choices[3*j:3*j+3]
                center = int(sum(bit for bit, _ in cloud) >= 2)
                errors += center != w
                varying += sum(active[w] for _, active in cloud)
            assert 3*errors <= 2*varying
            checked += 1
    # Given an old word, construct the actual first-pair masks without
    # exposing either private bit in the order chosen for the equality.
    for x in range(2):
        masks = [6 if x == (f & 1) else 3 for f in forbidden]
        assert signatures(forbidden, masks, x) == [(0,)*4, (0,)*4]
    return checked


def distance_controls():
    # Compute the minimum degree of a polynomial supported on one selector
    # pattern on the satisfying lifts by testing GF(2) evaluation subspaces.
    # A nonzero stable evaluation can be restricted to one such pattern by
    # multiplying selectors. Conversely one supported function spans a chart.
    n_old = 2
    copies = 3
    sites = n_old*(copies+1)
    cols = sorted(range(1 << sites), key=int.bit_count)
    masks = [sum(1 << (v*(copies+1)+j+1) for j in range(copies))
             for v in range(n_old)]
    checked = 0
    for old_words in ((0,), (1,), (3,), (1, 2), (0, 1, 3)):
        for target in range(4):
            rows = []
            fibers = {}
            for old in old_words:
                for free in range(1 << (n_old*copies)):
                    lift = sum(((((free >> (v*copies)) & 7) << 1) | ((old >> v) & 1))
                               << (v*(copies+1)) for v in range(n_old))
                    pattern = tuple((old >> v & 1, lift & masks[v]) if ((old ^ target) >> v & 1)
                                    else None for v in range(n_old))
                    fibers[pattern] = fibers.get(pattern, 0) | (1 << len(rows))
                    rows.append(lift)
            evaluations = [sum((lift & mon == mon) << i for i, lift in enumerate(rows))
                           for mon in cols]
            all_rows = (1 << len(rows))-1

            def dim(vectors):
                pivots = {}
                for vec in vectors:
                    while vec:
                        high = vec.bit_length()-1
                        if high not in pivots:
                            pivots[high] = vec
                            break
                        vec ^= pivots[high]
                return len(pivots)

            for degree in range(sites+1):
                bank = evaluations[:sum(m.bit_count() <= degree for m in cols)]
                rank = dim(bank)
                if any(dim([v & (all_rows ^ group) for v in bank]) < rank for group in fibers.values()):
                    break
            isolating_degrees = {}
            for w_index, w in enumerate(old_words):
                for d in range(n_old + 1):
                    old_evals = [sum((old & mon == mon) << j for j, old in enumerate(old_words))
                                 for mon in range(1 << n_old) if mon.bit_count() <= d]
                    omit_w = [col & ~(1 << w_index) for col in old_evals]
                    if dim(omit_w) < dim(old_evals):
                        isolating_degrees[w] = d
                        break
                assert isolating_degrees[w] <= len(old_words).bit_length() - 1
            assert degree == min(copies*(old ^ target).bit_count() + isolating_degrees[old]
                                 for old in old_words)
            nearest = min((old ^ target).bit_count() for old in old_words)
            assert copies*nearest <= degree <= copies*nearest + n_old
            assert degree // copies == nearest
            if len(old_words) == 1:
                assert degree == copies*nearest
            checked += 1
    return checked


if __name__ == '__main__':
    results, subspaces = stable_checks()
    histogram, support, isolations = xor_controls()
    print(f"Threshold YES/NO/open YES (identity rank, stable rank, solutions, dual patterns): {results}")
    print(f"All {subspaces} candidate subspaces audited; nonconstant detection and invisible banks checked.")
    print(f"81 XOR orderings: 73 active in both orientations, four in each single orientation.")
    print(f"All 2047 four-bit quadratics: minimum nonzero support {support}; "
          f"{isolations} selector intersections isolate full-degree point indicators.")
    print("Repeated old-center inequalities and both witness-dependent orders:", repeated_center_checks())
    print("Minimum semantic degrees against exact distances and old isolating degrees:", distance_controls())
