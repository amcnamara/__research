"""Check cubical fibers, interpolation spaces, witness clauses and the colored compiler."""
from itertools import combinations, product
from random import Random


def fiber_masks(rows, cols):
    # Entries in a 2x2-bit block are indexed by its binary literal word.
    ans = []
    for row in rows:
        if not row:
            ans.append(None)
            continue
        allowed = [u for u in range(1 << cols) if row >> u & 1]
        masks = [sum(1 << b for b in (0, 1) if any((u >> i & 1) == b for u in allowed))
                 for i in range(cols)]
        if any(all(v >> (u >> i & 1) & 1 for i, v in enumerate(masks)) != bool(row >> u & 1)
               for u in range(1 << cols)):
            return None
        ans.append(tuple(masks))
    return ans


def echelon(vectors):
    piv = {}
    for vector in vectors:
        while vector:
            i = vector.bit_length() - 1
            if i not in piv:
                piv[i] = vector
                break
            vector ^= piv[i]
    return piv


def span_checks():
    count = 0
    masks4 = [fiber_masks([r], 2) is not None for r in range(16)]
    for table in range(1 << 16):
        rows = [(table >> (4 * i)) & 15 for i in range(4)]
        if not all(masks4[r] for r in rows):
            continue
        cols = [sum((r >> j & 1) << i for i, r in enumerate(rows)) for j in range(4)]
        if not all(masks4[c] for c in cols):
            continue
        rb, cb = echelon(rows), echelon(cols)
        products = [sum((r if c >> i & 1 else 0) << (4 * i) for i in range(4))
                    for r in rb.values() for c in cb.values()]
        assert len(echelon(products + [table])) == len(rb) * len(cb)
        count += 1
    return count


def satisfies(clauses, bits):
    return all(any(bits[i] == val for i, val in clause) for clause in clauses)


def clause_check(rng):
    count = 0
    for _ in range(120):
        parts = ((0, 1), (2, 3), (4, 5))
        clauses = []
        for _ in range(rng.randrange(3, 11)):
            clause = tuple((rng.choice(p), rng.randrange(2)) for p in parts if rng.randrange(4))
            clauses.append(clause)
        vals = list(product(range(2), repeat=6))
        for part in parts:
            other = tuple(i for i in range(6) if i not in part)
            profiles = {}
            for x in vals:
                if satisfies(clauses, x):
                    profiles.setdefault(tuple(x[i] for i in other), []).append(x)
            for outside, words in profiles.items():
                pins = dict(zip(other, outside))
                for i in part:
                    permitted = {x[i] for x in words}
                    active = {v for clause in clauses for j, v in clause if j == i and
                              all(jj == i or pins[jj] != vv for jj, vv in clause)}
                    assert permitted == (active if active else {0, 1})
                    shortened = [tuple(l for l in clause if l[0] != i) for clause in clauses]
                    assert (permitted == {0, 1}) == satisfies(shortened, words[0])
                    count += 1
            # Compress five observed outside words by their coordinate profiles.
            chosen = list(profiles)[:5]
            if chosen:
                signatures = list(zip(*chosen))
                for x in chosen:
                    assert all(x[a] == x[b] for a, b in combinations(range(len(x)), 2)
                               if signatures[a] == signatures[b])
                for y in product(range(2), repeat=len(set(signatures))):
                    assign = dict(zip(sorted(set(signatures)), y))
                    outside = tuple(assign[s] for s in signatures)
                    trial = {tuple(x[i] for i in part) for x in vals
                             if tuple(x[i] for i in other) == outside and satisfies(clauses, x)}
                    assert trial == {tuple(x[i] for i in part) for x in profiles.get(outside, [])}
    return count


def compiler_check(rng):
    checks = 0
    patterns = 0
    for _ in range(90):
        original = [tuple((i, rng.randrange(2)) for i in rng.sample(range(4), rng.randrange(1, 4)))
                    for _ in range(rng.randrange(2, 5))]
        clauses, colors, labels = [], [], []
        for clause in original:
            row = []
            for color, (var, val) in enumerate(clause):
                row.append((len(colors), val))
                colors.append(color)
                labels.append(var)
            clauses.append(tuple(row))
        for var in range(4):
            ix = [i for i, label in enumerate(labels) if label == var]
            if len(ix) < 2:
                continue
            for a, b in zip(ix, ix[1:] + ix[:1]):
                if colors[a] == colors[b]:
                    new = len(colors)
                    labels.append(var)
                    colors.append((colors[a] + 1) % 3)
                    clauses.append(((a, 0), (new, 1)))
                    a = new
                clauses.append(((a, 0), (b, 1)))
        assert all(len({colors[i] for i, _ in clause}) == len(clause) for clause in clauses)
        assert all(sum(any(i == j for j, _ in clause) for clause in clauses) <= 3 for i in range(len(colors)))
        for old in product(range(2), repeat=4):
            assert satisfies(clauses, tuple(old[i] for i in labels)) == satisfies(original, old)
        # A full exhaust on the smaller compilations also checks absence of spurious extensions.
        if len(labels) <= 11:
            for new in product(range(2), repeat=len(labels)):
                if satisfies(clauses, new):
                    assert len(set(zip(labels, new))) == len(set(labels))
                patterns += 1
        checks += 1
    return checks, patterns


if __name__ == '__main__':
    random = Random(2171029)
    print('two-shore tables with cubical fibers', span_checks())
    print('clause state witnesses', clause_check(random))
    print('colored compilers and enumerated extensions', compiler_check(random))
