"""Print a proper five-occurrence obstruction and test all its two-copy odd lists."""

from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import product
from operator import xor
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import forbid
from check_unconditioned_three_occurrence_native_sources import literal_score
from decoding_old_witnesses_from_short_odd_outer_lists import clauses_by_component, parity_set
from odd_right_labels_for_conditioned_folded_sat_queries import folded_right_bit, project


# The four matrices in J. Sheekey, thesis, Theorem 1.7. One integer per row.
BASIS = ((1, 2, 0), (0, 2, 4), (6, 4, 0), (0, 1, 3))
NONZERO = tuple(range(1, 8))
EVEN = (0, 3, 5, 6)
GUARD = (0, 3)
ZERO = (0,)


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b10011
    return c


@cache
def matrix(a):
    return tuple(reduce(xor, (row[i] for j, row in enumerate(BASIS) if a >> j & 1), 0)
                 for i in range(3))


def column_action(rows, v):
    return sum(((row & v).bit_count() % 2) << i for i, row in enumerate(rows))


def site(i, a):
    return 15*i + a


@cache
def correlation(v, w):
    # Helpers have signature zero; every other signature is one output index and one field point.
    if v == 0 or w == 0:
        return 0
    i, a = divmod(v-1, 15)
    j, b = divmod(w-1, 15)
    return (matrix(mul(a+1, b+1))[i] >> j) & 1


def old_cells():
    rows = []
    for a in range(1, 16):
        rows.append((tuple(site(i, a) for i in range(3)), NONZERO))
        low = a & -a
        if a == low:
            continue
        for i in range(3):
            names = (site(i, a), site(i, low), site(i, a ^ low))
            for forbidden in (1, 2, 4, 7):
                rows.append((forbid(names, forbidden), EVEN))
    assert len(rows) == 147
    return rows


def print_split(blocks):
    rows = []
    sig = {}
    next_name = 1
    all_helpers = []
    for _ in range(blocks):
        copies = defaultdict(list)
        for old, allowed in old_cells():
            new = []
            for literal in old:
                name = next_name
                next_name += 1
                sig[name] = abs(literal)
                copies[abs(literal)].append(name)
                new.append(name if literal > 0 else -name)
            rows.append((tuple(new), allowed))
        helpers = []
        for clones in copies.values():
            assert len(clones) >= 3
            for u, v in zip(clones, clones[1:] + clones[:1]):
                h = next_name
                next_name += 1
                helpers.append(h)
                sig[h] = 0
                for literal in (h, -h):
                    rows.append(((-u, v, literal), GUARD))
        assert len(helpers) == 441
        all_helpers.append(helpers)
    for i, local in enumerate(all_helpers):
        after = all_helpers[(i+1) % blocks]
        for j in range(0, 441, 3):
            a, b, c = local[j], local[j+1], after[j+2]
            rows.extend((row, ZERO) for row in ((-a, -b, -c), (-a, b, -c), (a, -b, -c)))
    return rows, sig


def moment(support):
    return sum((sum(((v >> i) & 1) * ((v >> (3+j)) & 1) for v in support) % 2)
               << (3*i+j) for i, j in product(range(3), repeat=2))


@cache
def local_tables(left, right):
    tables = {}
    for a, b in product(left, repeat=2):
        if (a ^ b) not in left:
            continue
        for c, d in product(right, repeat=2):
            if (c ^ d) in right:
                labels = tuple(sorted(parity_set((a | (c << 3), b | (d << 3),
                                                  (a ^ b) | ((c ^ d) << 3)))))
                tables.setdefault(moment(labels), labels)
    return tables


@cache
def answer_to_types(a, b):
    x, left = a
    y, right = b
    M = sum(correlation(v, w) << (3*i+j) for i, v in enumerate(x) for j, w in enumerate(y))
    labels = local_tables(left, right)[M]
    assert len(labels) in (1, 3) and all((z & 7) in left and (z >> 3) in right for z in labels)
    for i, j in product(range(3), repeat=2):
        actual = parity_set(project(label, (i, j)) for label in labels)
        assert actual == ({1, 2, 3} if correlation(x[i], y[j]) else {0})
    return labels


def audit_split(blocks):
    rows, sig = print_split(blocks)
    clauses = [r for r, _ in rows]
    assert len(list(clauses_by_component(clauses))) == 1
    assert set(Counter(abs(v) for r in clauses for v in r).values()) == {5}
    witness = {v:0 if t == 0 else ((1 + (t-1) % 15) >> ((t-1)//15)) & 1 for v, t in sig.items()}
    assert literal_score(clauses, witness) == blocks
    types = []
    by_scope = {}
    for row, allowed in rows:
        names = tuple(map(abs, row))
        # All occurrences on a shared printed scope have the same tuple order and joint allowance.
        descriptor = (tuple(sig[v] for v in names), allowed)
        assert by_scope.setdefault(tuple(sorted(names)), (names, descriptor)) == (names, descriptor)
        for value in allowed:
            assert any((value >> i) & 1 == (v > 0) for i, v in enumerate(row))
        types.append(descriptor)
    classes = Counter(types)
    counts = Counter()
    for a, n in classes.items():
        for b, m in classes.items():
            counts[len(answer_to_types(a, b))] += n*m
    assert sum(counts.values()) == len(rows)**2
    # Independently construct and visit every indexed context on the one-block source.
    if blocks == 1:
        actual = Counter(len(answer_to_types(a, b)) for a in types for b in types)
        assert actual == counts
    return len(sig), len(rows), len(classes), counts


def field_and_optimum():
    assert all(sorted(mul(a, b) for b in range(1, 16)) == list(range(1, 16)) for a in range(1, 16))
    assert all(len({column_action(matrix(a), v) for v in range(8)}) == 4 for a in range(1, 16))
    maps_by_failures = Counter()
    for basis in product(range(8), repeat=4):
        vals = [reduce(xor, (w for i, w in enumerate(basis) if a >> i & 1), 0) for a in range(1, 16)]
        maps_by_failures[vals.count(0)] += 1
    assert min(maps_by_failures) == 1 and sum(maps_by_failures.values()) == 4096
    return maps_by_failures


def shared_folding():
    rows, sig = print_split(1)
    rng = Random(391151)
    by_scope = defaultdict(list)
    for row, allowed in rows:
        names = tuple(map(abs, row))
        by_scope[names].append((row, (tuple(sig[v] for v in names), allowed)))
    scopes = list(by_scope)
    checks = 0
    for _ in range(160):
        names = [rng.choice(scopes) for j in range(2)]
        partners = [by_scope[n] for n in names]
        bits = {}
        for (row, a), (other, b) in product(*partners):
            labels = answer_to_types(a, b)
            domain = sum(1 << z for z in range(64) if all(
                any((z >> (3*j+i)) & 1 == (v > 0) for i, v in enumerate(clause))
                for j, clause in enumerate((row, other))))
            for j in range(64):
                mask = (1 << j) & domain
                canonical = min(mask, domain ^ mask)
                bit = folded_right_bit(labels, domain, canonical)
                assert bits.setdefault(canonical, bit) == bit
                checks += 1
            for coords in product(range(3), repeat=2):
                for f in (1, 2, 3, 7, 12, 14):
                    g = rng.getrandbits(64) & domain
                    forced = sum(1 << z for z in range(64) if f >> project(z, coords) & 1 == 0)
                    h = g ^ (domain & forced)
                    p = sum((f >> project(z, coords)) & 1 for z in labels) % 2
                    assert p ^ folded_right_bit(labels, domain, g) ^ folded_right_bit(labels, domain, h)
                    checks += 1
    return checks


def repair_from_a_failed_anchor():
    rows, sig = print_split(1)
    clauses = [row for row, _ in rows]
    anchor = next(row for row, allowed in rows if allowed == NONZERO)
    raw = {v:0 for v in sig}
    failures = {i for i, row in enumerate(clauses) if literal_score([row], raw)}
    seven = []
    for mask in range(1, 8):
        word = {v:sum(correlation(t, sig[w]) for j, w in enumerate(anchor) if mask >> j & 1) % 2
                for v, t in sig.items()}
        left = {i for i, row in enumerate(clauses) if literal_score([row], word)}
        assert left <= failures
        seven.append(len(left))
    assert sum(seven) == len(failures) == 15 and min(seven) == 1
    return seven


if __name__ == "__main__":
    print("Every binary linear map by number of failed nonzero tests", field_and_optimum())
    print("Single and connected triple cells, actual sizes, local types and complete list-width counts",
          audit_split(1), audit_split(3))
    print("Shared right masks and noiseless signed tests", shared_folding())
    print("Seven ordinary words from one failed anchor", repair_from_a_failed_anchor())
