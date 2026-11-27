"""Finite local witnesses for native PC proof transfer; the degree theorem uses a paper."""

from itertools import product
from three_hole_augmentations import two_sat


def cycle(guards, false_bits, sites):
    return [(g, b, sites[j], 0, sites[(j + 1) % len(sites)], int(j == len(sites) - 1))
            for j, (g, b) in enumerate(zip(guards, false_bits))]


def violations(rows, guard, right):
    return [row for row in rows
            if int(guard[row[0]] == row[1]) + (right[row[2]] ^ row[3])
            + (right[row[4]] ^ row[5]) == 2]


def clauses_for_right(rows, guard):
    clauses = []
    for g, b, j, e, k, f in rows:
        if guard.get(g) is None:
            continue
        active = (guard[g] == b)
        for x, y in product(range(2), repeat=2):
            if int(active) + (x ^ e) + (y ^ f) == 2:
                clauses.append(((j+1) * (-1 if x else 1), (k+1) * (-1 if y else 1)))
    return clauses


def fixed_core():
    triangles = []
    chosen = {}
    left = {g: 0 for g in range(9)}
    for group in range(3):
        for forbidden in range(1, 8):
            j = group * 21 + 3 * (forbidden - 1)
            sites = list(range(j, j + 3))
            rows = cycle(range(3*group, 3*group+3), [(forbidden >> k) & 1 for k in range(3)], sites)
            right = next(dict(zip(sites, values)) for values in product(range(2), repeat=3)
                         if not violations(rows, left, dict(zip(sites, values))))
            chosen.update(right)
            triangles.extend(rows)
    rows = list(triangles)
    order = [21*group+j for j in range(21) for group in range(3)]
    for j, k in zip(order, order[1:]+order[:1]):
        third = 3 - j//21 - k//21
        rows.append((3*third, 0, j, chosen[j], k, chosen[k]))
    rows.append((7, 1, 0, chosen[0], 24, chosen[24]))
    assert len(rows) == 127 and not violations(rows, left, chosen)
    scopes = [{("g", g), ("r", j), ("r", k)} for g, _, j, _, k, _ in rows]
    assert all(len(a & b) <= 1 for i, a in enumerate(scopes) for b in scopes[:i])
    possible = []
    for bits in product(range(2), repeat=9):
        guard = dict(enumerate(bits))
        if two_sat(63, clauses_for_right(rows, guard)) is not None:
            possible.append(bits)
    assert possible == [(0,)*9]
    conditions = clauses_for_right(rows, left)
    for j, val in chosen.items():
        wrong = (j+1) * (1 if val == 0 else -1)
        assert two_sat(63, conditions + [(wrong, wrong)]) is None
    return 512, len(chosen), sum(range(len(rows)))


def conflict_transfer():
    tested = substitutions = collisions = 0
    for bad in product(range(2), repeat=3):
        # g0 is t; g1..3 are occurrence copies; g4 is the activated-clause helper.
        for guard_ids, bad_local in (((0, 1, 4), (1, bad[0], 0)),
                                     ((4, 2, 3), (1, bad[1], bad[2]))):
            rows = cycle(guard_ids, bad_local, (0, 1, 2))
            easy = dict.fromkeys(range(5), 0)
            right_easy = next(list(bits) for bits in product(range(2), repeat=3)
                              if not violations(rows, easy, bits))
            # Each of the three private constant anchors has value zero.
            pins = [(5, 0, j, right_easy[j], j+3, 0) for j in range(3)]
            pinned_rows = rows + pins
            anchor_units = [(-j, -j) for j in range(4, 7)]
            ids = tuple(sorted(set(guard_ids) | {5}))
            images = []
            for x in product(range(2), repeat=3):
                hard = dict(enumerate((1, *x, int(x[0] == bad[0]), 1)))
                candidates = [(*bits, 0, 0, 0) for bits in product(range(2), repeat=3)]
                right = next((v for v in candidates if not violations(pinned_rows, hard, v)), candidates[0])
                images.append((x, hard, right))
                for row in pinned_rows:
                    for bad_lits in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
                        g, pole, j, e, k, f = row
                        corner = (int(hard[g] == pole), right[j] ^ e, right[k] ^ f) == bad_lits
                        assert not corner or x == bad
                        substitutions += 1
            for values in product((-1, 0, 1), repeat=len(ids)):
                partial = {g: val for g, val in zip(ids, values) if val >= 0}
                def contradiction(assign):
                    return two_sat(6, anchor_units + clauses_for_right(pinned_rows, assign)) is None
                if not contradiction(partial):
                    continue
                if any(contradiction({h:v for h,v in partial.items() if h != g}) for g in partial):
                    continue
                excluded = {x for x, hard, _ in images if all(hard[g] == v for g, v in partial.items())}
                assert not excluded or excluded == {bad}
                collisions += bool(excluded)
                tested += 1
    return tested, substitutions, collisions


def pad_sections():
    # A raw pad column in the hard section can affect several rights but its
    # unique left coordinate makes all columns independent.
    pad_columns = (0b00110001, 0b10000010, 0b01000100)
    checked = 0
    for mask in range(1, 256):
        columns = [(mask & col).bit_count() % 2 for col in pad_columns]
        if not any(columns):
            continue
        chosen = pad_columns[columns.index(1)]
        for x in range(8):
            # C(x) has a cubic bit, representing an arbitrary native local section.
            c = (x << 4) ^ ((x == 7) << 7)
            for b in (0, 1):
                adjust = ((mask & c).bit_count() % 2) ^ b
                raw = c ^ (chosen if adjust else 0)
                assert (mask & raw).bit_count() % 2 == b
                checked += 1
    return checked


if __name__ == "__main__":
    print("Constant core left words, forced right sites, linear-scope comparisons:", *fixed_core())
    print("Minimal local conflicts, substituted corners, nonzero images:", *conflict_transfer())
    print("Dense probe and released-pad sections:", pad_sections())
