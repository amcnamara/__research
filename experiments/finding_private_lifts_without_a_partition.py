"""Find overlapping private-lift certificates on anonymously printed native clauses."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone, failed
from one_relative_active_sign_of_an_isolated_native_word import monotone_rows, recover_signed_rows


class Signs:
    def __init__(self, sites):
        self.parent = {i: i for i in sites}
        self.sign = {i: 0 for i in sites}

    def find(self, site):
        root = self.parent[site]
        if root != site:
            root, delta = self.find(root)
            self.sign[site] ^= delta
            self.parent[site] = root
        return self.parent[site], self.sign[site]

    def relate(self, a, b, difference):
        x, p = self.find(a)
        y, q = self.find(b)
        if x == y:
            return p ^ q == difference
        self.parent[x] = y
        self.sign[x] = p ^ q ^ difference
        return True


def sites(row):
    return [abs(lit) for lit in row]


def passes(row, word):
    return len({word[abs(lit)] ^ (lit < 0) for lit in row}) > 1


def component_list(adjacency, removed):
    left = set(adjacency) - removed
    while left:
        seed = left.pop()
        seen = {seed}
        queue = [seed]
        while queue:
            node = queue.pop()
            new = adjacency[node] & left
            left.difference_update(new)
            seen.update(new)
            queue.extend(new)
        yield frozenset(seen)


def classify(rows, boundary, limit=7):
    all_sites = {v for row in rows for v in sites(row)}
    signs = Signs(all_sites)
    scopes = defaultdict(set)
    for row in rows:
        ordered = sorted(row, key=abs)
        scope = tuple(sites(ordered))
        mask = sum(int(lit < 0) << k for k, lit in enumerate(ordered))
        scopes[scope].add(min(mask, mask ^ 7))
    for scope, masks in scopes.items():
        for m, n in combinations(masks, 2):
            delta = m ^ n
            if delta.bit_count() == 2:
                delta ^= 7
            i, j = [k for k in range(3) if not delta >> k & 1]
            required = 1 ^ ((m >> i) & 1) ^ ((m >> j) & 1)
            if not signs.relate(scope[i], scope[j], required):
                return {}, {}
    groups = {v: signs.find(v) for v in all_sites}
    roots = sorted({root for root, _ in groups.values()})
    if len(roots) > limit:
        return None, None
    fills = defaultdict(list)
    for values in product((0, 1), repeat=len(roots)):
        pins = dict(zip(roots, values))
        word = {v: pins[root] ^ bit for v, (root, bit) in groups.items()}
        if all(passes(row, word) for row in rows):
            key = tuple(word[v] for v in boundary)
            if len(fills[key]) < 2:
                fills[key].append(word)
    return {key: ws[0] for key, ws in fills.items() if len(ws) == 1}, fills


def discover(rows):
    adjacency = defaultdict(set)
    incidence = defaultdict(list)
    for row in rows:
        for i in sites(row):
            adjacency[i].update(j for j in sites(row) if i != j)
            incidence[i].append(row)
    equations = Signs(adjacency)
    seen, certified = set(), []
    ambiguous = 0
    for size in (1, 2):
        for boundary in combinations(sorted(adjacency), size):
            cut = set(boundary)
            for part in component_list(adjacency, cut):
                if part in seen:
                    continue
                seen.add(part)
                neighbors = sorted(set.union(*(adjacency[v] for v in part)) - part)
                local = {row for v in part for row in incidence[v]}
                singleton, fills = classify(local, neighbors)
                if singleton is None:
                    continue
                assert singleton  # these fixtures are isolated up to complement
                ambiguous += sum(len(lst) == 2 for lst in fills.values())
                certified.append(part)
                representatives = {}
                for v in next(iter(singleton.values())):
                    column = tuple(word[v] for word in singleton.values())
                    normalized = tuple(bit ^ column[0] for bit in column)
                    if normalized in representatives:
                        u, first = representatives[normalized]
                        assert equations.relate(v, u, first ^ column[0])
                    else:
                        representatives[normalized] = (v, column[0])
    assert len({equations.find(v)[0] for v in adjacency}) == 1
    overlap = sum(bool(a & b and a - b and b - a) for a, b in combinations(certified, 2))
    return {v: equations.find(v)[1] for v in adjacency}, len(seen), ambiguous, overlap


def lock_rows(a, b, private):
    rows = []
    for i, v in enumerate(private):
        w, k = private[(i+1) % len(private)], private[(i+2) % len(private)]
        rows.extend(((v, -w, k), (v, -w, -k)))
    return rows + [(a, b, private[0]), (private[0], -private[1], a)]


def native_fixture():
    n = 3
    rows = []
    phases = (1, 0, 1)
    for u, v in combinations(range(3), 2):
        a = u + 1
        b = (v + 1) * (-1 if phases[u] ^ phases[v] else 1)
        for _ in range(2):
            private = list(range(n + 1, n + 6))
            n += len(private)
            rows.extend(lock_rows(a, b, private))
        ring = list(range(n + 1, n + 4))
        n += len(ring)
        for i, z in enumerate(ring):
            w = ring[(i+1) % len(ring)]
            rows.extend(((a, z, w), (b, z, w), (a, b, z)))
    # One additional rigid cell shares a single base site. Removing that
    # site and different second sites gives genuinely overlapping interiors.
    cell = [1, n+1, n+2, n+3, n+4]
    for i, site in enumerate(cell):
        nxt, spectator = cell[(i+1) % len(cell)], cell[(i+2) % len(cell)]
        rows.extend(((site, -nxt, spectator), (site, -nxt, -spectator)))
    positive, names, links, size = monotone_rows(rows)
    types, raw, copies, packets = compile_monotone(positive, balance=False)
    rng = Random(88701)
    permutation = list(range(len(types)))
    rng.shuffle(permutation)
    anonymous_types = [None] * len(types)
    for v, kind in enumerate(types):
        anonymous_types[permutation[v]] = kind
    anonymous_rows = [tuple((permutation[abs(x)-1] + 1) * (-1 if x < 0 else 1) for x in row)
                      for row in raw]
    rng.shuffle(anonymous_rows)
    pulled, native_names = recover_signed_rows(anonymous_types, anonymous_rows)
    recovered = [tuple((v+1) * (-1 if neg else 1) for v, neg in row) for row in pulled]

    # Scope discovery gets only signed clauses recovered from the anonymous graph.
    solution, candidates, duplicates, overlap = discover(recovered)
    assert all(passes(row, solution) for row in recovered)
    assert duplicates > 0 and overlap > 0
    lifted = [None] * len(types)
    mono = [None] * size
    for old in range(len(names)):
        term, flip = native_names[permutation[copies[old][0]]]
        mono[old] = solution[term+1] ^ flip
    for left, right in links:
        spin = mono[left[0]]
        for side, bit in ((left, spin), (right, 1-spin)):
            for i in side:
                assert mono[i] in (None, bit)
                mono[i] = bit
    for old, refs in copies.items():
        for v in refs:
            lifted[v] = mono[old]
    for a, b, c, d in packets:
        spin = lifted[a] if lifted[a] is not None else lifted[b]
        assert spin is not None and lifted[a] in (None, spin) and lifted[b] in (None, spin)
        lifted[a] = lifted[b] = lifted[c] = spin
        lifted[d] = rng.randrange(2)
    assert all(v is not None for v in lifted) and not any(failed(row, lifted) for row in raw)
    print(f"{candidates} distinct interiors, {duplicates} duplicate boundary settings, "
          f"{overlap} overlapping certified pairs, {len(raw)} anonymous native rows passed")


def period_and_support():
    private = list(range(3, 10))
    rows = lock_rows(1, 2, private)
    counts = []
    for b in (0, 1):
        energies = []
        for mask in range(1 << len(private)):
            word = {1: 0, 2: b} | {site: (mask >> i) & 1 for i, site in enumerate(private)}
            energies.append(sum(not passes(row, word) for row in rows))
        counts.append(energies.count(0))
        if b == 1:
            assert [i for i, e in enumerate(energies) if not e] == [0, (1 << len(private))-1]
            periods = [a for a in range(len(energies))
                       if all(e == energies[x ^ a] for x, e in enumerate(energies))]
            assert periods == [0]
    assert counts == [1, 2] and [c*c % 3 for c in counts] == [1, 1]
    print("Two locks have counts 1/4, equal residues 1/1, and no wrong-branch score period")


def shared_majority_control():
    def majority(inputs, out):
        return [(a, b, -out) for a, b in combinations(inputs, 2)]

    def constant_parities(words, names):
        return {mask for mask in range(1 << len(names))
                if len({sum(word[names[i]] for i in range(len(names)) if mask >> i & 1) % 2
                        for word in words}) == 1}

    boundary = [1, 2, 3]
    tables = [classify(majority(lits, out), boundary)[0]
              for lits, out in (((1, 2, 3), 4), ((-1, -2, 3), 5))]
    assert all(len(table) == 8 for table in tables)
    for j, table in enumerate(tables):
        assert constant_parities(table.values(), boundary + [4+j]) == {0}
    joint = [tables[0][setting] | tables[1][setting] for setting in tables[0]]
    assert constant_parities(joint, [1, 2, 3, 4, 5]) == {0, 0b11011}
    assert all(w[1] ^ w[2] ^ w[4] ^ w[5] == 1 for w in joint)
    print("Aligned terminal tuples certify the four-site parity absent from both individual hulls")


def second_filling_control():
    for accepted in (set(), {1}, {0, 3}):
        local = {}
        for guard in (0, 1):
            local[guard] = [(s, y) for s in (0, 1) for y in range(4)
                            if (s == 0 and y == 0) or (guard and s == 1 and y in accepted)]
        assert local[0] == [(0, 0)]
        assert local[1][0] == (0, 0) and (len(local[1]) > 1) == bool(accepted)


if __name__ == '__main__':
    period_and_support()
    shared_majority_control()
    second_filling_control()
    native_fixture()
