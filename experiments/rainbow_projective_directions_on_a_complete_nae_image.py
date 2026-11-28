"""Check the full-support ternary extension, local charts, and Boolean gap accounting."""

from collections import Counter, defaultdict
from itertools import product


RAYS = ((1, 0), (0, 1), (1, 1), (1, 2))
SIGNED = (-1, 1)


def add(p, q):
    return tuple((x+y) % 3 for x, y in zip(p, q))


def scale(s, p):
    return tuple((s*x) % 3 for x in p)


def ray(p):
    assert p != (0, 0)
    return p if p in RAYS else scale(-1, p)


def dot(p, q):
    return sum(x*y for x, y in zip(p, q)) % 3


def chart(row, points):
    vectors = [points[abs(t)] for t in row]
    value = (0, 0)
    for t, v in zip(row, vectors):
        value = add(value, scale(1 if t > 0 else -1, v))
    occupied = {ray(v) for v in vectors}
    assert len(occupied) == 3 and ray(value) in occupied
    projections = []
    for v in product(range(3), repeat=2):
        labels = [dot(v, a) for a in vectors]
        if dot(v, value) and all(labels):
            projections.append(tuple(1 if t == 1 else -1 for t in labels))
    assert len(projections) == 2 and projections[0] == tuple(-x for x in projections[1])
    return set(projections)


def lift(rows):
    points, work, links, segment_rows = [None], [], [], []
    groups = defaultdict(list)
    middle, helpers = [], []
    def site(v):
        points.append(v)
        return len(points)-1
    for row in rows:
        new = []
        for t, field in zip(row, RAYS[:3]):
            s = 1 if t > 0 else -1
            u = site(scale(s, field))
            groups[abs(t)].append(u)
            new.append(s*u)
        work.append(tuple(new))
    for group in groups.values():
        if len(group) <= 1:
            continue
        pairs = list(zip(group, group[1:]))
        if len(group) >= 3:
            pairs.append((group[-1], group[0]))
        for u, v in pairs:
            links.append((u, v))
            path = [u, v]
            if ray(points[u]) == ray(points[v]):
                r = site(next(vect for vect in RAYS if ray(points[u]) != vect))
                middle.append(r)
                path.insert(1, r)
            for x, y in zip(path, path[1:]):
                h = site(add(points[x], points[y]))
                helpers.append(h)
                segment_rows.extend([(x, -y, h), (x, -y, -h)])
    out = work + segment_rows
    assert len(out) <= 13*len(rows)
    assert max(Counter(abs(t) for row in out for t in row).values()) <= 5
    return points, out, work, links, groups, middle, helpers


def attach(rows):
    result = list(rows)
    last = max(abs(t) for row in rows for t in row)
    for j, row in enumerate(rows):
        a, b, d = [last + 3*j + t for t in (1, 2, 3)]
        result += [(a, b, abs(row[0])), (a, -b, d)]
    return result


def bit(word, site):
    return 1-2*((word >> (abs(site)-1)) & 1)


def naeloss(row, word):
    return int(len({bit(word, t)*(1 if t>0 else -1) for t in row}) == 1)


def check_link_tables():
    count = 0
    for p, q in product(product(range(3), repeat=2), repeat=2):
        if (0, 0) in (p, q) or ray(p) == ray(q):
            continue
        h = add(p, q)
        points = [None, p, q, h]
        for sign in SIGNED:
            row = (1, -2, sign*3)
            assert chart(row, points) == {(1, 1, -1), (-1, -1, 1)}
            assert add(add(p, scale(-1, q)), scale(sign, h)) == (scale(-1, p) if sign == 1 else q)
            count += 1
    print(f"{count} independent ordered endpoint and signed helper checks")


def check_printed(rows, exhaustive):
    points, out, work, links, groups, mids, helpers = lift(rows)
    menus = [chart(row, points) for row in out]
    for row, menu in zip(work, menus):
        signs = [1 if t>0 else -1 for t in row]
        assert menu == {(t*signs[0], t*signs[1], -t*signs[2]) for t in SIGNED}
    if not exhaustive:
        return
    nclone = 3*len(rows)
    assert max(u for group in groups.values() for u in group) == nclone
    assert len(points) <= 18
    best = {}
    for word in range(1 << (len(points)-1)):
        loss = sum(naeloss(row, word) for row in out)
        chart_loss = sum(tuple(bit(word, t) for t in row) not in allowed
                         for row, allowed in zip(out, menus))
        key = word % (1 << nclone)
        old = best.get(key, (len(out)+1, len(out)+1))
        best[key] = min(old[0], loss), min(old[1], chart_loss)
    degree = max(2, max(map(len, groups.values())))
    for clone, (loss, chart_loss) in best.items():
        broken = sum(bit(clone, u) != bit(clone, v) for u, v in links)
        assert loss == sum(naeloss(row, clone) for row in work) + broken
        assert chart_loss == sum(tuple(bit(clone, t) for t in row) not in allowed
                                 for row, allowed in zip(work, menus)) + 2*broken
        majority = sum(1 << (i-1) for i, group in groups.items()
                       if sum(bit(clone, u) for u in group) < 0)
        rounded_loss = sum(naeloss(row, majority) for row in rows)
        assert 2*rounded_loss <= degree*loss
    return min(q[0] for q in best.values()), min(q[1] for q in best.values())


def check_no_cycles():
    rows = [(1, x*2, y*3) for x, y in product(SIGNED, repeat=2)]
    assert all(sum(naeloss(row, word) for row in rows) == 1 for word in range(8))
    points, out, work, links, groups, mids, helpers = lift(rows)
    for row in out:
        chart(row, points)
    best = len(out)
    for w in range(1 << 12):
        broken = sum(bit(w, u) != bit(w, v) for u, v in links)
        fixed_loss = sum(naeloss(row, w) for row in work) + broken
        majority = sum(1 << (i-1) for i, group in groups.items() if sum(bit(w,u) for u in group)<0)
        assert 2*sum(naeloss(row, majority) for row in rows) <= 4*fixed_loss
        best = min(best, fixed_loss)
    assert best == 1
    print("4,096 clone assignments on a NO input with genuine four-occurrence cycles")


def test_padding():
    # A padded row yields one independent contrary pair; verify that private
    # A/B charts cannot both synchronize and realize the two work patterns.
    originals = [(1, 2, -3), (-1, 2, 4), (3, 2, -4)]
    augmented = attach(originals)
    for w in range(1 << 4):
        extension = w
        for j, row in enumerate(originals):
            c = bit(w, row[0])
            if c == 1:
                extension |= 3 << (4+3*j)
        assert sum(naeloss(row, extension) for row in augmented) == sum(naeloss(row,w) for row in originals)
    points, out, work, links, groups, mids, helpers = lift(augmented)
    menus = [chart(row, points) for row in out]
    checked = set()
    for j in range(len(originals)):
        a, b = 5+3*j, 6+3*j
        left, right = work[len(originals)+2*j:len(originals)+2*j+2]
        left_menu, right_menu = menus[len(originals)+2*j:len(originals)+2*j+2]
        for x, y in product(left_menu, right_menu):
            assert x[0] != y[0] or x[1] != y[1]
        cells = {abs(t) for t in (*left[:2], *right[:2])}
        assert cells == set(groups[a]+groups[b]) and not cells & checked
        checked |= cells
    assert len(out) <= 39*len(originals)
    print("all 16 source words preserve their losses under the anchor padding")


if __name__ == "__main__":
    check_link_tables()
    assert check_printed([(1, 2, 3), (1, -2, 4)], True) == (0, 1)
    assert check_printed([(1, 2, 3), (-3, -2, 1)], True) is not None
    check_printed([(1, 2, 3), (1, -2, 4), (1, 2, -5)], False)
    check_no_cycles()
    test_padding()
    print("exhausted all printed words on two lifts; the YES foil has minimum NAE loss 0, chart loss 1")
