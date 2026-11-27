"""Exact controls for parity rank, signed Pfaffian sieving and the guarded star."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random


def independent_indices(vectors):
    pivots = {}
    for index, vec in enumerate(vectors):
        while vec:
            pivot = vec.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vec
                yield index
                break
            vec ^= pivots[pivot]


def syndrome_basis(loads):
    columns = (sum((word[i] % 2 ^ 1) << j for j, word in enumerate(loads))
               for i in range(len(loads[0])))
    return tuple(independent_indices(columns))


def matching_graph(n, retained):
    """Return (u, v, selected-site index) including zero-cost filler edges."""
    size = len(retained)
    edges, optional, free = [], [], []
    for site in range(n):
        rows = [i for i, row in enumerate(retained) if site in row]
        if len(rows) == 1:
            rows.append(size)
            optional.append(size)
            size += 1
        if rows:
            assert len(rows) == 2
            edges.append((*rows, site))
        else:
            free.append(site)
    if size % 2:
        optional.append(size)
        size += 1
    edges.extend((a, b, None) for a, b in combinations(optional, 2))
    for site in free:
        edges.extend([(size, size + 1, site), (size, size + 1, None)])
        size += 2
    return size, edges


def character_coefficient(size, edges, edge_weights, omitted, basis, pin):
    target = len(omitted)
    endpoints = {site: (a, b) for a, b, site in edges if site is not None}
    forced = {v: site for site, value in pin.items() if value
              for v in endpoints[site]}
    sites = [site for site in pin if pin[site]]
    if len(forced) < 2 * len(sites):
        return 0
    result = 0
    for character in range(1 << len(basis)):
        outgoing = [[] for _ in range(size)]
        for (a, b, site), weight in zip(edges, edge_weights):
            if site in pin and not pin[site]:
                continue
            if any(v in forced and forced[v] != site for v in (a, b)):
                continue
            count = sum(site in row for row in omitted)
            signature = sum((site in omitted[row]) << j for j, row in enumerate(basis))
            if (signature & character).bit_count() % 2:
                weight = -weight
            outgoing[a].append((b, count, weight))

        @lru_cache(None)
        def pf(vertices, cost):
            if not vertices:
                return int(cost == 0)
            first_bit = vertices & -vertices
            first = first_bit.bit_length() - 1
            others = vertices ^ first_bit
            total = 0
            for partner, load, weight in outgoing[first]:
                bit = 1 << partner
                if not (others & bit) or load > cost:
                    continue
                sign = (-1) ** ((others & (bit - 1)).bit_count() % 2)
                total += sign * weight * pf(others ^ bit, cost - load)
            return total

        result += (-1) ** character.bit_count() * pf((1 << size) - 1, target)
    assert result % (1 << len(basis)) == 0
    return result // (1 << len(basis))


def compare_algorithms():
    rng = Random(98671)
    queries = 0
    max_rank = 0
    for case in range(72):
        n = 5 + case % 3
        seed = {0, n - 1}
        available = [row for row in combinations(range(n), 3) if len(seed.intersection(row)) == 1]
        rng.shuffle(available)
        retained = []
        for candidate in available:
            if len(retained) >= case % 5:
                break
            if all(sum(i in row for row in retained) < 2 for i in candidate):
                retained.append(candidate)
        remaining = [row for row in available if row not in retained]
        omitted = remaining[:1 + case % 4]
        words = [w for w in product(range(2), repeat=n)
                 if all(sum(w[i] for i in row) == 1 for row in retained)]
        loads = [tuple(sum(w[i] for i in row) for row in omitted) for w in words]
        basis = syndrome_basis(loads)
        max_rank = max(max_rank, len(basis))
        full = {w for w, load in zip(words, loads) if all(v == 1 for v in load)}
        size, edges = matching_graph(n, retained)
        weights = [rng.randrange(1, 1 << 40) for _ in edges]
        pins = [{}] + [{site: bit} for site in range(n) for bit in range(2)]
        pins.extend({0: a, n - 1: b} for a, b in product(range(2), repeat=2))
        for pin in pins:
            compatible = lambda w: all(w[j] == bit for j, bit in pin.items())
            truth = any(compatible(w) for w in full)
            found = False
            for owners in product(*(omitted[j] for j in basis)):
                face = [(w, v) for w, v in zip(words, loads) if compatible(w)
                        and all(w[owner] and v[j] == 1 for owner, j in zip(owners, basis))]
                if face:
                    assert all(all(k % 2 for k in load) for _, load in face)
                    best, objective = min(((w, sum(v)) for w, v in face), key=lambda p: p[1])
                    if objective == len(omitted):
                        assert best in full
                        found = True
            assert truth == found
            coeff = character_coefficient(size, edges, weights, omitted, basis, pin)
            assert (coeff != 0) == truth
            queries += 1
    return queries, max_rank


def disk(x, y, z, prefix):
    p, q, s = (prefix + c for c in 'pqs')
    return [(x, p, q), (y, q, s), (z, s, p)]


def solutions(rows):
    sites = sorted({v for row in rows for v in row})
    for bits in product(range(2), repeat=len(sites)):
        word = dict(zip(sites, bits))
        if all(sum(word[v] for v in row) == 1 for row in rows):
            yield word


def guarded_block():
    star = [('p', 'a' + str(i), 'b' + str(i)) for i in range(1, 4)]
    leaves = ['b1', 'a2', 'b2', 'a3', 'b3']
    caps = {}
    for leaf in leaves:
        boundary = (leaf, leaf + 'y', leaf + 'z')
        caps[leaf] = disk(*boundary, leaf) + [boundary]
    first = disk('h', 'a1', 'w', 'f')
    second = disk('w', 'a1', 'out', 'g')
    core = star + first + second
    all_rows = core + [row for cap in caps.values() for row in cap]
    counts = Counter(v for row in all_rows for v in row)
    assert all(2 <= d <= 3 for v, d in counts.items() if v not in ('h', 'out'))
    cap_lifts = {leaf: {bit: [w for w in solutions(rows) if w[leaf] == bit]
                        for bit in range(2)} for leaf, rows in caps.items()}
    assert all(tuple(map(len, lifts.values())) == (2, 1) for lifts in cap_lifts.values())
    by_input = Counter()
    seen = {v: set() for v in counts}
    witnesses = 0
    for core_word in solutions(core):
        assert core_word['out'] == core_word['h']
        for lifts in product(*(cap_lifts[v][core_word[v]] for v in leaves)):
            word = dict(core_word)
            for extra in lifts:
                word.update(extra)
            for v, bit in word.items():
                seen[v].add(bit)
            by_input[word['h']] += 1
            for j in range(3):
                leaf = star[j][2]
                changed = word | cap_lifts[leaf][1 - word[leaf]][0]
                failed = [i for i, row in enumerate(all_rows) if sum(changed[v] for v in row) != 1]
                assert failed == [j] and sum(changed[v] for v in star[j]) % 2 == 0
                witnesses += 1
    assert by_input == {0: 80, 1: 80} and all(values == {0, 1} for values in seen.values())
    return by_input, witnesses


def chain_ranks():
    for t in range(1, 9):
        for constant_odd in (True, False):
            loads = [tuple(h + 2 * bit for bit in a) for h in ((1,) if constant_odd else (0, 1))
                     for a in product(range(2), repeat=t)]
            assert len(syndrome_basis(loads)) == int(not constant_odd)
            # Unit real changes (scaled by 2) give an explicit nonsingular t by t minor.
            assert all(tuple(1 + 2 * (i == j) for i in range(t)) in loads for j in range(t))
            if not constant_odd and not t % 2:
                assert any(sum(row) == t and all(not k % 2 for k in row) for row in loads)


def field_modulus(s):
    for candidate in range((1 << s) | 1, 2 << s, 2):
        for divisor in range(2, 1 << (1 + s // 2)):
            remainder = candidate
            while remainder.bit_length() >= divisor.bit_length():
                remainder ^= divisor << (remainder.bit_length() - divisor.bit_length())
            if not remainder:
                break
        else:
            return candidate
    raise AssertionError("No irreducible polynomial found")


def modular_product(a, b, modulus):
    result = 0
    mask = 1 << (modulus.bit_length() - 1)
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & mask:
            a ^= modulus
    return result


def check_hashes():
    totals = 0
    assert {w['z'] for w in solutions([('c','l','r'), ('l','s','u'), ('r','s','u'),
                                        ('c','z','b')])} == {0}
    for t in range(2, 10):
        syndromes = set()
        for cut in range(t + 1):
            pulse = int(cut < t) << cut
            for y in range(1 << t):
                if y.bit_count() == pulse.bit_count():
                    syndromes.add(y ^ pulse)
        expected = {(1 << a) | (1 << b) for a, b in combinations(range(t), 2)}
        assert syndromes == expected | {0}
        assert len(list(independent_indices(sorted(syndromes)))) == t - 1
        s = max(1, (len(expected) * (t - 1)).bit_length())
        modulus = field_modulus(s)
        bad_roots = set()
        for alpha in range(1 << s):
            powers = [1]
            for _ in range(1, t):
                powers.append(modular_product(powers[-1], alpha, modulus))
            if len(set(powers)) < t:
                bad_roots.add(alpha)
        assert len(bad_roots) < 1 << s
        totals += len(syndromes)
    return totals


def collector_count(t, monomers, desired):
    # A present terminal wire has an exterior leaf and must be matched.
    size = 3 * t
    edges = []
    for i in range(t):
        left, outlet, right = 3 * i, 3 * i + 1, 3 * i + 2
        edges.extend([(left, outlet), (outlet, right), (right, left)])
        if monomers & (1 << i):
            edges.append((outlet, size))
            size += 1
        if i:
            edges.append((left - 1, left))
    if desired ^ (t % 2):
        edges.append((3 * t - 1, size))
        size += 1
    neighbors = [0] * size
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a

    @lru_cache(None)
    def count(vertices):
        if not vertices:
            return 1
        first = vertices & -vertices
        others = vertices ^ first
        choices = neighbors[first.bit_length() - 1] & others
        result = 0
        while choices:
            partner = choices & -choices
            choices ^= partner
            result += count(others ^ partner)
        return result

    return count((1 << size) - 1)


def check_collectors():
    tests = 0
    for t in range(1, 9):
        for pattern, parity in product(range(1 << t), range(2)):
            assert collector_count(t, pattern, parity) == int(pattern.bit_count() % 2 == parity)
            tests += 1
    return tests


if __name__ == '__main__':
    chain_ranks()
    queries, rank = compare_algorithms()
    counts, defects = guarded_block()
    print(f"{queries} marked or pinned optimum and Pfaffian comparisons, maximum binary rank {rank}")
    print(f"Guarded lift counts {dict(counts)}, {defects} separate unit syndromes, 16 chain ranks")
    print(f"{check_hashes()} scalar-slice syndrome cases, {check_collectors()} face-parity signatures")
