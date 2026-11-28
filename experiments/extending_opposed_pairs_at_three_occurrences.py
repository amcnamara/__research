"""Exact occurrence-path, erasure, and promised next-pair controls for signed NAE."""

from collections import Counter
from itertools import combinations, product


def bit(word, site):
    return (word >> site) & 1


def mono(values):
    return len(set(values)) == 1


def source_loss(rows, word):
    return sum(mono(bit(word, i)^s for i, s in row) for row in rows)


class Split:
    """Occurrence and intermediate sites come first, followed by link helpers."""
    def __init__(self, rows, occurrence_order=None):
        self.rows = rows
        n = 1+max(i for row in rows for i, _ in row)
        self.groups = [[] for _ in range(n)]
        self.suffix = []
        count = 0
        for row in rows:
            assert len(row) == len({i for i, _ in row}) == 3
            sites = []
            for i, sign in row:
                self.groups[i].append((count, sign))
                sites.append(count)
                count += 1
            self.suffix.append(tuple(sites))
        assert all(self.groups)
        if occurrence_order is not None:
            for group in self.groups:
                ordered = list(occurrence_order(tuple(group)))
                if sorted(ordered) != sorted(group):
                    raise ValueError("an occurrence order must permute the variable's sites")
                group[:] = ordered
        self.occurrences = count
        self.links = []
        for group in self.groups:
            for (u, s), (v, t) in zip(group, group[1:]):
                if s == t:
                    self.links.extend(((u, count), (count, v)))
                    count += 1
                else:
                    self.links.append((u, v))
        self.core = count
        self.prefix = [(u, v, count+j) for j, (u, v) in enumerate(self.links)]

    def structural_checks(self):
        scopes = self.prefix+self.suffix
        degrees = Counter(i for row in scopes for i in row)
        assert all(len(set(row)) == 3 for row in scopes) and max(degrees.values()) <= 3
        assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(scopes, 2))
        parent = list(range(self.core+len(self.links)))

        def root(u):
            while parent[u] != u:
                u = parent[u]
            return u

        for u, v, helper in self.prefix:
            assert degrees[helper] == 1 and len({root(u), root(v), root(helper)}) == 3
            parent[root(u)] = root(v)
        assert len({root(i) for i in range(self.core)}) == len(self.groups)

    def lift(self, old):
        core = sum((bit(old, j)^s) << u for j, group in enumerate(self.groups) for u, s in group)
        for u, v in self.links:
            if v >= self.occurrences:
                core |= (1-bit(core, u)) << v
        return core

    def decode_and_round(self, new):
        old = changed = 0
        for j, group in enumerate(self.groups):
            ones = sum(bit(new, u)^s for u, s in group)
            old |= int(2*ones > len(group)) << j
            changed += min(ones, len(group)-ones)
        return old, changed

    def suffix_loss(self, new):
        return sum(mono(bit(new, i) for i in row) for row in self.suffix)

    def broken(self, new):
        return sum((bit(new, u) == bit(new, v)) << j for j, (u, v) in enumerate(self.links))


def small_lifts(rows):
    split = Split(rows)
    split.structural_checks()
    d = max(map(len, split.groups))
    size = 1 << len(split.links)
    fibers = Counter()
    minima = [len(rows)+1]*size
    compatible = 0
    for core in range(1 << split.core):
        broken = split.broken(core)
        z, changed = split.decode_and_round(core)
        loss = split.suffix_loss(core)
        assert changed <= (d//2)*broken.bit_count()
        assert source_loss(rows, z) <= loss+changed
        if not broken:
            assert split.lift(z) == core and source_loss(rows, z) == loss
            for helpers in range(size):
                word = core | (helpers << split.core)
                assert all(not mono(bit(word, u) for u in row) for row in split.prefix)
                fibers[z] += 1
        # For this core, enumerate all erasures honoring the surviving equations.
        optional = (size-1) ^ broken
        extra = optional
        while True:
            removed = broken | extra
            minima[removed] = min(minima[removed], loss)
            compatible += 1
            if not extra:
                break
            extra = (extra-1) & optional
    raw_losses = [source_loss(rows, z) for z in range(1 << len(split.groups))]
    assert fibers == Counter({z: size for z in range(len(raw_losses))})
    optimum = min(raw_losses)
    assert minima[0] == optimum
    assert all(optimum <= best+(d//2)*removed.bit_count() for removed, best in enumerate(minima))
    return sum(fibers.values()), compatible


def projective_obstruction():
    # These four proper rows forbid the four complementary pairs on three old sites.
    rows = [tuple((i, s) for i, s in enumerate((0, a, b))) for a, b in product(range(2), repeat=2)]
    split = Split(rows)
    split.structural_checks()
    optimum = min(source_loss(rows, x) for x in range(8))
    assert optimum == 1
    # Minimize erased links over intermediates for each fixed occurrence word.
    damaged_with_zero_loss = 0
    for occ in range(1 << split.occurrences):
        assigned = occ
        for u, v in split.links:
            if v >= split.occurrences:
                assigned |= (1-bit(assigned, u)) << v
        changes = sum((bit(occ, u)^s) != (bit(occ, v)^t) for group in split.groups
                      for (u, s), (v, t) in zip(group, group[1:]))
        assert split.broken(assigned).bit_count() == changes
        z, minority = split.decode_and_round(assigned)
        loss = split.suffix_loss(assigned)
        assert source_loss(rows, z) <= loss+minority and minority <= 2*changes
        assert optimum <= loss+2*changes
        damaged_with_zero_loss += loss == 0 and changes > 0
    assert damaged_with_zero_loss > 0
    return rows, 1 << split.occurrences


def chain_loss(lits, first, second):
    a, b, c, s, t = lits
    return int(mono((a, b, first))) + mono((1-first, c, second)) + mono((1-second, s, t))


def switch_control(obstruction):
    five = {}
    for lits in product(range(2), repeat=5):
        choices = [chain_loss(lits, u, v) for u, v in product(range(2), repeat=2)]
        five[lits] = min(choices)
        assert five[lits] == mono(lits)
    for lits in product(range(2), repeat=5):
        a, b, c, s, t = lits
        other = a, b, c, 1-s, 1-t
        # Sum both independent chains directly before optimizing their four helpers.
        actual = min(chain_loss(lits, u, v)+chain_loss(other, w, z)
                     for u, v, w, z in product(range(2), repeat=4))
        assert actual == five[lits]+five[other] == ((s == t) and mono((a, b, c)))

    counts = 0
    for rows in (obstruction, obstruction[:-1], obstruction[:1]):
        best = {}
        for s, t, h in product(range(2), repeat=3):
            selector = 1-s, t, h
            best[s, t, h] = min(
                int(mono(selector)) + sum(five[tuple(bit(x, i)^a for i, a in row)+(s, t)]
                                          + five[tuple(bit(x, i)^a for i, a in row)+(1-s, 1-t)]
                                          for row in rows) for x in range(8))
        old = min(source_loss(rows, x) for x in range(8))
        assert min(best.values()) == 0
        for i, j in combinations(range(3), 2):
            allowed = [v for (s, t, h), v in best.items() if (1-s, t, h)[i] != (1-s, t, h)[j]]
            assert min(allowed) == (old if (i, j) == (0, 1) else 0)
            counts += 1

        # Actually split and lift one promised prefix witness, even on the old NO.
        current = 6  # old raw ids 0..2, s=3, t=4, h=5
        body = [((3, 1), (4, 0), (5, 0))]
        old_word = (1 << 4)  # s=0, t=1, h=0, old data all zero
        for row in rows:
            for sign in (0, 1):
                u, v = current, current+1
                current += 2
                body.extend(((row[0], row[1], (u, 0)), ((u, 1), row[2], (v, 0)),
                             ((v, 1), (3, sign), (4, sign))))
                vals = tuple(bit(old_word, i)^a for i, a in row)+(sign, 1-sign)
                f, g = next((f, g) for f, g in product(range(2), repeat=2)
                            if chain_loss(vals, f, g) == 0)
                old_word |= (f << u) | (g << v)
        split = Split(body)
        split.structural_checks()
        test_word = split.lift(old_word)
        assert split.broken(test_word) == split.suffix_loss(test_word) == 0
        assert source_loss(body, old_word) == 0
    return counts


def test_prefixes(rows, read_two):
    n = 1+max(i for row in rows for i, _ in row)
    words = range(1 << n)
    losses = [source_loss(rows, w) for w in words]
    scopes = [sum(1 << i for i, _ in row) for row in rows]
    choices = []
    for row in rows:
        local = []
        for (i, a), (j, b) in combinations(row, 2):
            ok = [bit(w, i)^a != bit(w, j)^b for w in words]
            local.append((i, j, ok))
        choices.append(local)
    histories = repairs = positive = 0

    def visit(k, components, feasible):
        nonlocal histories, repairs, positive
        histories += 1
        if read_two:
            assert any(losses[w] == 0 for w in feasible)
        if k == len(rows):
            return
        if read_two:
            slots = Counter(components[i] for row in rows[k:] for i, _ in row)
            assert max(slots.values()) <= 2
            assert len({components[i] for i, _ in rows[k]}) >= 2
        candidates = 0
        for i, j, ok in choices[k]:
            allowed = [w for w in feasible if ok[w]]
            if not allowed:
                continue
            candidates += 1
            left, right = components[i], components[j]
            if left == right:
                assert allowed == feasible
            else:
                remaining = scopes[k+1:]
                boundaries = [sum(bool(s & c) and bool(s & ~c) for s in remaining)
                              for c in (left, right)]
                for w in feasible:
                    if ok[w]:
                        continue
                    changed = [w^left, w^right]
                    assert all(v in allowed for v in changed)
                    extras = [losses[v]-losses[w] for v in changed]
                    assert all(d <= bound for d, bound in zip(extras, boundaries))
                    assert min(extras) <= min(boundaries)
                    repairs += 1
                    positive += min(extras) > 0
            merged = [left | right if c in (left, right) else c for c in components]
            visit(k+1, merged, allowed)
        if read_two:
            assert candidates > 0

    visit(0, [1 << i for i in range(n)], list(words))
    return histories, repairs, positive


def cyclic_prefix_checks(obstruction):
    # Each variable is one K4 edge, used once in each of its endpoint rows.
    edges = list(combinations(range(4), 2))
    total = Counter()
    for mask in range(1 << len(edges)):
        rows = [tuple((j, bit(mask, j) if v == b else 0)
                      for j, (a, b) in enumerate(edges) if v in (a, b)) for v in range(4)]
        h, r, p = test_prefixes(rows, True)
        total.update(histories=h, repairs=r, positive=p)
    # These read-three rows leave a single complementary solution pair. A supplied
    # completion may incur a genuine positive cost under either component flip.
    _, r, p = test_prefixes(obstruction[1:], False)
    total.update(repairs=r, positive=p)
    assert total["positive"] > 0
    return total


if __name__ == "__main__":
    fibers = erasures = 0
    for signs in product(range(2), repeat=6):
        rows = [tuple((i, signs[3*j+i]) for i in range(3)) for j in range(2)]
        words, cuts = small_lifts(rows)
        fibers += words
        erasures += cuts
    no, occurrences = projective_obstruction()
    next_pairs = switch_control(no)
    prefixes = cyclic_prefix_checks(no)
    print(f"64 signed sources, {fibers:,} prefix-honoring full lifts and "
          f"{erasures:,} compatible core/erasure comparisons.")
    print(f"{occurrences:,} occurrence words on an old NO; 32 wide gates, "
          f"512 two-chain helper settings, and {next_pairs} promised next-pair minima.")
    print(f"{prefixes['histories']:,} read-two prefix histories and {prefixes['repairs']:,} "
          f"component-flip comparisons, including {prefixes['positive']:,} positive repair costs.")
