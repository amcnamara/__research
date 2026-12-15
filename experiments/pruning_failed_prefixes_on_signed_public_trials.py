"""Prune a single suspect without being told where a failed path first left SAT.

The physical tests use the numbered trials. The larger transfer reuses the
binary-path compiler and an independent one-hot solver on the projected rows.
Tiny truth tables stand in for the open deletion rule; no scalable rule is
supplied to this argument.
"""
from collections import Counter
from itertools import permutations, product

from reading_a_signed_cross_through_binary_hash_paths import (
    Program, all_clauses, histories, large_check,
)


def signature(mask, i):
    # Branch zero is a known witness, later branches hold the candidates.
    choices = 2*mask+1
    return ({1} if choices >> i & 1 else set()) | ({0} if choices >> (i+1) else set())


def audit(mask, row):
    assert all(options == signature(mask, j) for j, options in enumerate(row))
    # The actual path answers zero throughout. Only the last occupied
    # alternative makes this a wrong forced answer.
    j, = [j for j, s in enumerate(row) if s == {1}]
    assert j == mask.bit_length()
    assert all(0 in s for s in row[:j])
    assert all(not s for s in row[j+1:])
    for answers in product(*(s or (0, 1) for s in row)):
        guess = answers.index(1)
        assert (2*mask+1) >> guess & 1
    return j


def physical():
    data = (4, 3, 173, 10, (0, 0, 0))
    masks = (9, 72, 18, 132, 288)
    # In this tiny instance the branch labels are precomputed truth tables.
    # Bank 0 can change several RHS bits. 1 and 2 are single-bit updates.
    banks = [(14, 4, 28, 16), (11, 9, 10, 8), (30, 31, 26, 27)]
    all_codes = sum(banks, ())
    assert len(set(all_codes)) == 12
    for a, b, c, d in banks[1:]:
        assert (a ^ b).bit_count() == (a ^ c).bit_count() == 1
        assert a ^ b ^ c == d
    results = histories(data, masks, all_codes, 8, (0, 1), exhaustive=True)
    for z in (0, 1):
        labels = {d: {b ^ z ^ 1 for b in results[d, z][0]} for d in all_codes}
        for mask in range(4):
            audit(mask, [labels[bank[mask]] for bank in banks])
        print("physical", z, "all candidate pairs, normalized zero error locations",
              [audit(mask, [labels[bank[mask]] for bank in banks]) for mask in range(4)])


def select_panels():
    # Probe p, two branch bits, dummy forced zero. The first bank switches
    # individual branch cells off. The second ties p to the current position
    # or a later witness. The third imposes the unique dummy.
    triples = all_clauses(3)
    remap = lambda names: [tuple(names[abs(v)-1]*(1 if v > 0 else -1) for v in c)
                           for c in triples]
    p = Program(4, remap([2, 3, 4]) + triples + remap([1, 2, 4]))
    def forbid(test):
        return sum(1 << j for j, c in enumerate(triples) if
                   test(sum((s < 0) << i for i, s in enumerate(c))))

    used = set()
    locations = {}
    direct = {}
    for mask in range(8):
        switches = forbid(lambda v: 1 <= v <= 3 and not (mask >> (v-1) & 1))
        labels = []
        for j in range(4):
            guards = forbid(lambda u: (u >> 1) < j or (u & 1) != int((u >> 1) == j))
            dummy = forbid(lambda u: u >= 4)
            code = switches | (guards << 8) | (dummy << 16)
            rhs = tuple(x & 1 for x in p.rows(code))
            assert rhs not in used
            used.add(rhs)
            locations[mask, j] = rhs
            surviving = [p.original(word) for word in large_check(p, code)]
            expected = [(v << 1) | int(v == j) for v in range(j, 4)
                        if (2*mask+1) >> v & 1]
            assert sorted(surviving) == expected
            labels.append({x & 1 for x in surviving})
        direct[mask] = audit(mask, labels)
    recover = []
    for bit in range(3):
        changed = set()
        for (mask, j), rows in locations.items():
            other = locations[mask ^ (1 << bit), j]
            k, = [k for k, (a, b) in enumerate(zip(rows, other, strict=True)) if a != b]
            changed.add(k)
        k, = changed
        recover.append(k)
    assert len(set(recover)) == 3
    # On these finite tables all branch occupancies are *input* bits, so a
    # direct reader of the public shifts can omit a position, even on YES.
    for (mask, j), rows in locations.items():
        public = sum((rows[k] ^ locations[0, 0][k]) << i for i, k in enumerate(recover))
        assert mask == public
        assert public.bit_length() == direct[mask]
    print("projected", len(locations), "distinct panels", p.k, "trits", len(p.links),
          "rows, direct reads", recover, "all error locations", list(direct.values()))
    return direct


def prune(direct):
    """Every permitted proof choice, with arbitrary reordering within a batch.

    Drop just one actual candidate, never the last occupied one in that
    ordering. Compress equal frontiers by adding counts, retaining duplicates
    of the same prefix within a frontier. Requirement on an empty row is
    existence only; this finite check allows every possible certificate.
    """
    permissions = {}
    for occupied in range(8):
        permitted = Counter()
        for order in permutations(range(3)):
            flags = sum((occupied >> j & 1) << i for i, j in enumerate(order))
            last = direct[flags]
            for i, j in enumerate(order, 1):
                if i != last:
                    permitted[j] += 1
        assert sum(permitted.values()) == (12 if occupied else 18)
        permissions[occupied] = permitted
    paths = nodes = 0
    seen = set()
    for original in range(256):
        frontier = Counter({(0, 0): 1})
        for stage in range(3):
            viable = {w >> (2-stage) for w in range(8) if original >> w & 1}
            doubled = Counter()
            for xs, count in frontier.items():
                doubled[tuple(2*x + i for x in xs for i in (0, 1))] += count
            frontier = doubled
            for deletion in range(2):
                following = Counter()
                for xs, count in frontier.items():
                    nodes += 1
                    assert len(xs) == 4-deletion
                    occupied = sum((x in viable) << i for i, x in enumerate(xs[:3]))
                    seen.add(occupied)
                    for j, ways in permissions[occupied].items():
                        kept = xs[:j]+xs[j+1:]
                        assert bool(original) == any(x in viable for x in kept)
                        following[kept] += count*ways
                frontier = following
        assert frontier
        if not original:
            assert sum(frontier.values()) == 18**6
        for xs, count in frontier.items():
            assert len(xs) == 2
            assert any(original >> x & 1 for x in xs) == bool(original)
            paths += count
    assert seen == set(range(8))
    # Being before a known later success safely permits deletion even for a
    # viable bucket. Deleting the final success instead can discard the only
    # one. With only the first candidate occupied, that step is forbidden.
    assert 0 in permissions[3] and 0 not in permissions[1]
    print("all 256 truth tables, 6 deletions, multiset states", nodes,
          "initial-order and certificate paths", paths, "empty", 18**6)


if __name__ == "__main__":
    prune(select_panels())
    physical()
