"""Recover paired orientations with one measured integer per partial sum.

The final full test has a separate budget. Inference from a trace only
proposes a direction and never excludes a trial on its own.
"""
from attachment_reads_on_switched_triangles import covering_guesses
from global_moment_test_for_a_prescribed_cubic_syndrome import gram_screen
from orient_disconnected_fields_by_the_first_surviving_gram_total import column_signs
from shared_integer_from_numbered_cubic_tables import settle, totals
from signed_directions_in_several_numbered_field_rows import verify


def plans(m, d):
    """Nonadaptive list containing every possible probe (support, flips).

    Only ordinary coordinates are encoded in the two masks. The 43-site
    group is fixed and present throughout.
    """
    u = m-1-d
    if not 1 <= d <= u:
        return
    base = (1 << u)-1
    for word in covering_guesses(u, d):
        for start in (word, word ^ base):
            for i in range(u):
                x = start ^ ((1 << i)-1)
                yield base, x
                for j in range(u):
                    yield base, x ^ (1 << j)
                for j in range(u, m-1):
                    small = base ^ (1 << i) ^ (1 << j)
                    yield small, x & small


def learn(m, d, failed, stats):
    """A short adaptive subsequence of plans. Returns ordinary reversal bits."""
    u = m-1-d
    if not 1 <= d <= u:
        return None
    base = (1 << u)-1
    for word in covering_guesses(u, d):
        if failed(base, word):
            break
    else:
        return None
    # Walk a path and its antipode. The complement test identifies the
    # end of the positive-correlation interval without a second integer.
    for start in (word, word ^ base):
        for i in range(u):
            x = start ^ ((1 << i)-1)
            if (not failed(base, x) or failed(base, x ^ (1 << i))
                    or failed(base, x ^ base)):
                continue
            stats.update(crossing=x, released=i)
            result = x
            for j in range(u):
                if failed(base, x ^ (1 << j)):
                    result ^= 1 << j
            for j in range(u, m-1):
                small = base ^ (1 << i) ^ (1 << j)
                if not failed(small, x & small):
                    result |= 1 << j
            return result
    return None


class Decline(Exception):
    pass


def recover(projected, ids, h, screen, stats):
    """Return a signed direction from proposals missing at least h sites.

    screen(support, signs, integer) returns one Gram survival bit.
    """
    cols = column_signs(projected[3], ids)
    if cols is None or h < 1:
        return None
    m, coordinates = cols
    sizes = [0]*m
    for j, _ in coordinates:
        sizes[j] += 1
    if m < 3 or sorted(sizes) != [30]*(m-1)+[43]:
        return None
    root = sizes.index(43)
    ordinary = [j for j in range(m) if j != root]
    place = {j: i for i, j in enumerate(ordinary)}
    d = (h+29)//30
    cache = {}
    stats.update(groups=m, missing=30*d, probes=0)
    root_ids = tuple(t for t, (j, _) in zip(ids, coordinates, strict=True) if j == root)
    root_terms = tuple(1-2*b for j, b in coordinates if j == root)
    eq = verify(projected, root_ids, root_terms)
    if eq is None:
        return None
    residue = totals(43, eq)[0]
    if residue not in (0, 13, 14):
        return None
    # The other orientation replaces the sum by 43 minus the sum.
    flip_root = int(residue == 0)
    target = stats['first'] = 13 if flip_root else residue

    def direction(mask, change):
        support, signs = [], []
        for t, (j, b) in zip(ids, coordinates, strict=True):
            if j == root:
                v = b ^ flip_root
            elif mask >> place[j] & 1:
                v = b ^ (change >> place[j] & 1)
            else:
                continue
            support.append(t)
            signs.append(1-2*v)
        return tuple(support), tuple(signs)

    def failed(mask, change):
        key = mask, change
        if key not in cache:
            support, signs = direction(mask, change)
            if len(ids)-len(support) != 30*d:
                raise Decline
            rows = verify(projected, support, signs)
            if rows is None or totals(len(support), rows)[0] != target:
                raise Decline
            stats['probes'] += 1
            cache[key] = not screen(support, signs, target)
        return cache[key]

    try:
        x = learn(m, d, failed, stats)
    except Decline:
        return None
    return None if x is None else direction((1 << (m-1))-1, x)[1]


def trial(tables, length, projected, ids, h, stats):
    """Apply the restricted search and then one separately charged full settle."""
    def screen(support, signs, w):
        terms = tuple((i, int(s == 1)) for i, s in zip(support, signs, strict=True))
        return gram_screen(tables, length+1, {}, total=(terms, w))

    signs = recover(projected, ids, h, screen, stats)
    if signs is None:
        return True
    rows = verify(projected, ids, signs)
    return settle(tables, length, ids, rows, stats.setdefault('full', {}))
