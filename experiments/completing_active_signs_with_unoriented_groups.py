"""Finite controls on unoriented predictions in the native four-class compiler."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone, failed, simplified


class Components:
    def __init__(self):
        self.parent = {}

    def find(self, x):
        self.parent.setdefault(x, x)
        while x != self.parent[x]:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def join(self, sites):
        first = self.find(sites[0])
        for site in sites[1:]:
            self.parent[self.find(site)] = first


def partition(rows, predicted):
    parts = Components()
    for row in rows:
        unknown = [i for i in row if i not in predicted]
        if unknown:
            parts.join(unknown)
    grouped = defaultdict(list)
    for j, row in enumerate(rows):
        unknown = [i for i in row if i not in predicted]
        key = ('free', parts.find(unknown[0])) if unknown else ('fixed', j)
        grouped[key].append(row)
    return list(grouped.values())


def project(types, raw):
    packets = defaultdict(list)
    work = []
    for row in raw:
        sites = [abs(lit) - 1 for lit in row]
        ds = [i for i in sites if types[i] == 3]
        if ds:
            packets[ds[0]].append([i for i in sites if i != ds[0]])
        else:
            assert all(lit > 0 for lit in row)
            work.append(sites)
    groups = Components()
    packet_sites = []
    for pairs in packets.values():
        sites = sorted({i for pair in pairs for i in pair})
        assert len(sites) == 3 and len(pairs) == 3
        assert len({tuple(sorted(pair)) for pair in pairs}) == 3
        groups.join(sites)
        packet_sites.append(sites)
    quotient = [tuple(groups.find(i) for i in row) for row in work]
    return groups, quotient, work, packet_sites


def loss(row, word):
    return int(len({word[i] for i in row}) == 1)


def fano_lines():
    return sorted({tuple(sorted((i, j, i ^ j))) for i, j in combinations(range(1, 8), 2)})


def native_rank_two_control():
    full = fano_lines()
    for source in (full, full[1:]):
        types, raw, _, _ = compile_monotone(source)
        groups, _, work, packets = project(types, raw)
        predicted = {i for i, t in enumerate(types) if t in (0, 1)}
        ranks = []
        for component in partition(work + packets, predicted):
            sites = {i for row in component for i in row}
            assert len(sites - predicted) == 1
            boundary = {groups.find(i) for i in sites & predicted}
            ranks.append(len(boundary) - 1)
        assert max(ranks) == 2
    print("Rank two with singleton free components on both full and punctured Fano images")


def affine_dimension(words):
    basis = {}
    for w in words:
        w ^= words[0]
        while w and w.bit_length() in basis:
            w ^= basis[w.bit_length()]
        if w:
            basis[w.bit_length()] = w
    return len(basis)


def ring_omissions():
    checks = 0
    for length in (3, 5, 7):
        rows = [(guard, i + 2, (i + 1) % length + 2)
                for i in range(length) for guard in (0, 1)]
        words = [tuple((w >> i) & 1 for i in range(length + 2))
                 for w in range(1 << (length + 2))]
        errors = [[loss(row, w) for row in rows] for w in words]
        perfect = [w for w, err in zip(words, errors) if not any(err)]
        assert {w[:2] for w in perfect} == {(0, 0), (1, 1)}
        for omitted in range(len(rows)):
            allowed = [j for j, err in enumerate(errors) if sum(err) == err[omitted]]
            assert affine_dimension(allowed) == length + 2
            checks += 1
    print(f"Full affine hull after each of {checks} single ring-row omissions")


def rail_source(edge_bits):
    rows = []
    for v in range(4):
        off = 8 * v
        rows += [tuple(off + i for i in row) for row in fano_lines() if row != (1, 2, 3)]
        rows.append((off + 1, off + 2, off + 8))
    first = 33
    for (u, v), sign in zip(combinations(range(4), 2), edge_bits):
        for pole in (0, 1):
            guards = (8*u + (8 if pole else 1), 8*v + (8 if pole ^ sign else 1))
            for i in range(5):
                for guard in guards:
                    rows.append((guard, first + i, first + (i + 1) % 5))
            first += 5
    return rows


def paired_messages(edge_bits):
    types, raw, _, _ = compile_monotone(rail_source(edge_bits))
    packed, rows, _, _ = project(types, raw)
    degrees = Counter(i for row in rows for i in row)
    padding = [row for row in rows if all(degrees[i] == 1 for i in row)]
    rows = [row for row in rows if any(degrees[i] > 1 for i in row)]
    cells = partition([row for row in rows if all(degrees[i] != 4 for i in row)], {})
    predicted = {}
    for group, cell in enumerate(cells):
        sites = sorted({i for row in cell for i in row})
        rails = [i for i in sites if degrees[i] > 4]
        assert len(sites) == 8 and len(rails) == 2
        anchor = rails[0]
        tables = [dict(zip(sites, values)) for values in product(range(2), repeat=8)]
        good = [word for word in tables if all(not loss(row, word) for row in cell)]
        for i in sites:
            differences = {word[i] ^ word[anchor] for word in good}
            if len(differences) == 1:
                predicted[i] = (group, differences.pop())
    assert len(cells) == 4 and len(predicted) == 16
    components = partition(rows, predicted)
    assert all(set(row) & predicted.keys() for row in rows)
    profiles = []
    for component in components:
        sites = {i for row in component for i in row}
        boundary = sites & predicted.keys()
        free = sorted(sites - predicted.keys())
        groups = sorted({predicted[i][0] for i in boundary})
        assert 1 <= len(groups) <= 2
        table = {}
        for relation in range(len(groups)):
            relative = {groups[0]: 0, groups[-1]: relation}
            fixed = {i: relative[predicted[i][0]] ^ predicted[i][1] for i in boundary}
            best_word, cost = None, len(component) + 1
            for values in product(range(2), repeat=len(free)):
                word = fixed | dict(zip(free, values))
                errors = sum(loss(row, word) for row in component)
                if errors < cost:
                    best_word, cost = word, errors
            table[relation] = (cost, best_word)
        profiles.append((groups, table))
    best = len(rows)
    for flips in product(range(2), repeat=4):
        quotient_word = {}
        total = 0
        weighted_xor = 0
        truncated = [0] * 4
        for groups, table in profiles:
            relation = flips[groups[0]] ^ flips[groups[-1]]
            cost, local = table[relation]
            weights = [item[0] for item in table.values()]
            weighted_xor += min(weights)
            if len(weights) == 2 and relation != weights.index(min(weights)):
                weighted_xor += max(weights) - min(weights)
            for cap in range(len(truncated)):
                costs = [min(cap + 1, value) for value in weights]
                minimum = min(costs)
                truncated[cap] += minimum
                if len(costs) == 2 and relation != costs.index(minimum):
                    truncated[cap] += max(costs) - minimum
            total += cost
            for i, bit in local.items():
                bit ^= flips[groups[0]]
                assert quotient_word.get(i, bit) == bit
                quotient_word[i] = bit
        assert total == weighted_xor == sum(loss(row, quotient_word) for row in rows)
        for cap, value in enumerate(truncated):
            assert min(cap + 1, value) == min(cap + 1, total)
        for row in padding:
            quotient_word.update(zip(row, (0, 0, 1)))
        word = [(i % 2 if t == 3 else quotient_word.get(packed.find(i), 0))
                for i, t in enumerate(types)]
        assert sum(failed(row, word) for row in raw) == total
        best = min(best, total)
    return best, len(raw)


def cutoff_control():
    # With the free D fixed, a packet still charges exactly one per mismatch.
    types, raw, _, packets = compile_monotone([(1, 2, 3)] * 2)
    u, v, w, d = packets[0]
    tile = [row for row in raw if any(abs(lit) - 1 == d for lit in row)]
    for left, right, private, d_bit in product(range(2), repeat=4):
        pins = {u: left, v: right, d: d_bit}
        offset, tails = simplified(tile, pins)
        values = {**pins, w: private}
        simplified_cost = offset + sum(not any(values[abs(lit)-1] ^ (lit < 0)
                                                for lit in tail) for tail in tails)
        assert simplified_cost == int(len({left, right, private}) > 1)


def transversal_control():
    def extend(space, form):
        return space | {x ^ form for x in space}

    def search(planes, current, remaining):
        missed = next((plane for plane in planes if not plane & current), None)
        if missed is None:
            return current
        if remaining:
            for form in missed:
                answer = search(planes, extend(current, form), remaining - 1)
                if answer is not None:
                    return answer
        return None

    planes = {frozenset((a, b, a ^ b)) for a, b in combinations(range(1, 16), 2)}
    spaces = {frozenset({0})} | {frozenset((0, a)) for a in range(1, 16)}
    spaces |= {frozenset({0}) | plane for plane in planes}
    rng = Random(130913)
    for _ in range(100):
        instance = rng.sample(sorted(planes, key=sorted), rng.randrange(1, 20))
        for h in range(3):
            possible = any(len(space) <= 1 << h and all(p & space for p in instance)
                           for space in spaces)
            assert (search(instance, {0}, h) is not None) == possible
    print("300 shared-plane searches compared to exhaustive binary subspaces")


if __name__ == '__main__':
    native_rank_two_control()
    ring_omissions()
    cutoff_control()
    phases = (1, 0, 0, 1)
    signs = [phases[u] ^ phases[v] for u, v in combinations(range(4), 2)]
    planted, size = paired_messages(signs)
    signs[0] ^= 1
    frustrated, other_size = paired_messages(signs)
    assert planted == 0 and frustrated == 2 and size == other_size
    print(f"All 16 orientations lifted on each {size}-row compiler output; "
          f"constrained optima {planted} and {frustrated}")
    transversal_control()
