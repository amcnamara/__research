"""Native modular elimination, matching counts, and a fully marked rigid control."""

from itertools import product

from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone
from one_relative_active_sign_of_an_isolated_native_word import monotone_rows
from reading_native_signs_from_matching_counts_modulo_three import graph, match_count


def passes(row, bits):
    return len({bits[i] for i in row}) > 1


def boundary_gadgets():
    pair = [(0, 1, 3), (0, 2, 3)]
    five = pair + [(0, 1, 4), (0, 2, 4), (0, 3, 4)]
    for rows in (pair, five, five + [(0, 1, 2)]):
        assert len(set(map(frozenset, rows))) == len(rows)
        n = max(map(max, rows)) + 1
        total = 0
        for a, b, c in product((0, 1), repeat=3):
            count = sum(all(passes(row, (a, b, c) + private) for row in rows)
                        for private in product((0, 1), repeat=n-3))
            exceptional = b == c != a
            if len(rows) == 2:
                assert count == 1 + exceptional
                assert count % 3 == (-1)**((a ^ b) * (a ^ c)) % 3
            elif len(rows) == 5:
                assert count == 1 + 2*exceptional
            else:
                assert count % 3 == int(b != c)
                assert bool(count) == (len({a, b, c}) > 1)
            total += count
        adjacency, _ = graph(rows)
        matches = match_count(adjacency)
        assert total % 3 == ((-1)**len(rows) * 2**n * matches) % 3
    for table in product((0, 1, 2), repeat=4):
        surviving = [i for i, value in enumerate(table) if value]
        if not surviving:
            continue
        candidates = []
        for coefficients in product((0, 1), repeat=4):
            c, a, b, d = coefficients
            if len(surviving) < 4 and d:
                continue
            values = [(-1)**(c ^ (a & (i & 1)) ^ (b & (i >> 1)) ^ (d & (i == 3))) % 3
                      for i in range(4)]
            if all(table[i] == values[i] for i in surviving):
                candidates.append(coefficients)
        assert candidates
    print("81 modular three-terminal tables and three unweighted perfect-matching counts")


def binary_rank(rows):
    base = {}
    for word in rows:
        while word and word.bit_length() in base:
            word ^= base[word.bit_length()]
        if word:
            base[word.bit_length()] = word
    return len(base)


def gauss(poly, variables):
    """Sum the phase by summing x_i and substituting its affine constraint."""
    scale = 1
    while True:
        bilinear = next((m for m in poly if m.bit_count() == 2), 0)
        if not bilinear:
            if any(m for m in poly):
                return 0
            return scale * (-1 if 0 in poly else 1) * 2**len(variables)
        i = bilinear & -bilinear
        j = bilinear ^ i
        substitute = {m ^ i for m in poly if m & i} - {j}
        reduced = {m for m in poly if not (m & (i | j))}
        for m in poly:
            if m & j and not m & i:
                for term in substitute:
                    reduced.symmetric_difference_update(((m ^ j) | term,))
        poly = reduced
        variables = variables - {i, j}
        scale *= 2


def rank_control(n, edges, bipartite):
    nbits = n + len(edges)
    poly = set()
    polar = [0] * nbits
    for e, (u, v) in enumerate(edges, n):
        for i, j in ((u, v), (u, e), (v, e)):
            poly.symmetric_difference_update(((1 << i) | (1 << j),))
            polar[i] ^= 1 << j
            polar[j] ^= 1 << i
        poly.symmetric_difference_update((1 << e,))
    rank = binary_rank(polar)
    assert rank >= 2 * (n - 1)
    value = gauss(poly, {1 << i for i in range(nbits)})
    assert value == (2**(len(edges)+1) if bipartite else 0)
    if nbits <= 10:
        assert value == sum((-1)**(sum((w & m) == m for m in poly) % 2)
                            for w in range(1 << nbits))
    return rank


def native_marked():
    # Two shared input bits, four independent private pairs and ten mask bits.
    checks = [(3, 1, 0), (1, 1, 1)]  # row mask, target, guard index
    width = 10
    ref = 2 * width + 1
    gates = []

    def nor(a, b):
        gates.append((a, b))
        return ref + len(gates)

    def neg(a):
        return nor(a, a)

    def both(a, b):
        return nor(neg(a), neg(b))

    def either(a, b):
        return neg(nor(a, b))

    def xor(a, b):
        neither = nor(a, b)
        return neg(nor(nor(a, neither), nor(b, neither)))

    outputs = []
    parity_roots = []
    for j, (row, target, guard) in enumerate(checks):
        parity = ref
        for i in range(2):
            if row >> i & 1:
                parity = xor(parity, i + 1)
        passed = parity if target else neg(parity)
        for pole in (0, 1):
            a = 3 + 4*j + 2*pole
            guard_match = guard + 1 if pole else neg(guard + 1)
            failure_mode = both(both(neg(passed), guard_match), neg(both(a, a+1)))
            outputs.append(either(both(passed, nor(a, a+1)), failure_mode))
            parity_roots.append((a, a+1))
    accept = outputs[0]
    for out in outputs[1:]:
        accept = both(accept, out)
    mark = ref
    for i in range(1, width+1):
        mark = xor(mark, both(i, width+i))

    def evaluate(bits, mask):
        wires = [0] + bits + [0] * width + [0]
        for a, b in gates:
            wires.append(mask ^ (wires[a] | wires[b]))
        return wires

    # Derive the affine support of each local table with unpinned external bits.
    candidates = set(range(4))
    for out, pair in zip(outputs, parity_roots):
        actual, modular = set(), set()
        for x in range(4):
            count = 0
            for pair_bits in range(4):
                bitword = x | (pair_bits << (pair[0] - 1))
                bits = [(bitword >> i) & 1 for i in range(width)]
                count += evaluate(bits, 1)[out]
            if count:
                actual.add(x)
            if count % 3:
                modular.add(x)
        assert len(actual) == 3 and len(modular) == 2
        candidates &= modular
    assert len(candidates) == 1
    extracted = candidates.pop()
    accepted = [w for w in range(1 << width)
                if evaluate([(w >> i) & 1 for i in range(width)], 1)[accept]]
    assert accepted == [extracted]
    logical = []
    for out, (a, b) in enumerate(gates, ref + 1):
        logical.extend(((a, b, out), (-out, -a, ref), (-out, -b, ref)))
    logical.append((accept, ref, ref))
    marks = [ref, *range(width + 1, 2*width + 1), mark]
    logical.extend((i, ref, -ref) for i in marks)
    positive, names, links, size = monotone_rows(logical)
    types, raw, copies, packets = compile_monotone(positive, balance=False)
    scope_keys = set()
    base = len(types) + 1
    for row in raw:
        a, b, c = sorted(map(abs, row))
        assert a < b < c
        scope_keys.add((a * base + b) * base + c)
    assert len(scope_keys) == len(raw)
    probes = [copies[row[0]][0] for row in positive[len(logical)-len(marks):len(logical)]]
    assert all(types[p] == 0 for p in probes)

    # Pack every public evidence setting into a separate bit.
    evidence_count = 1 << width
    ones = (1 << evidence_count) - 1
    mask_columns = [sum(((h >> i) & 1) << h for h in range(evidence_count)) for i in range(width)]
    wires = [0] + [ones * ((extracted >> i) & 1) for i in range(width)] + mask_columns + [0]
    for a, b in gates:
        wires.append(ones ^ (wires[a] | wires[b]))
    reference = mask_columns[0]
    expected = sum(((h & extracted).bit_count() % 2) << h for h in range(evidence_count))
    assert wires[accept] == ones and wires[mark] == expected
    word = [wires[abs(lit)] ^ reference ^ (ones if lit < 0 else 0) for lit in names]
    word.extend([None] * (size - len(names)))
    for left, right in links:
        value = word[left[0]]
        for side, bit in ((left, value), (right, ones ^ value)):
            for i in side:
                assert word[i] in (None, bit)
                word[i] = bit
    physical = [None] * len(types)
    for old, sites in copies.items():
        for site in sites:
            physical[site] = word[old]
    for a, b, c, d in packets:
        value = physical[a] if physical[a] is not None else physical[b]
        assert value is not None and physical[a] in (None, value) and physical[b] in (None, value)
        physical[a] = physical[b] = physical[c] = value
        physical[d] = mask_columns[d % width]
    assert all(v is not None for v in physical)
    for row in raw:
        a, b, c = [physical[abs(lit)-1] ^ (ones if lit < 0 else 0) for lit in row]
        assert ((a ^ b) | (a ^ c)) == ones
    assert [physical[p] ^ reference for p in probes] == [wires[v] for v in marks]
    print(f"Unpinned modular tables found the unique full word {extracted}; "
          f"all {evidence_count} masks passed on {len(raw)} native clauses")


if __name__ == '__main__':
    boundary_gadgets()
    rank_control(3, [(0, 1), (1, 2), (0, 2)], False)
    rank_control(4, [(0, 1), (1, 2), (2, 3), (0, 3)], True)
    cube = [(u, u ^ (1 << i)) for u in range(32) for i in range(5) if not u >> i & 1]
    print("32-site hypercube phase rank", rank_control(32, cube, True))
    native_marked()
