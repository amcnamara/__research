"""Independent raw Hall menus, including overfull words and voluntary changes.

No stored Hall price, projection, solver, selector or path is used.
The tight induction itself is in TwoHallRowsThroughArbitrarySwitches.lean.
"""
from collections import Counter
from itertools import combinations, product

ROOT = 0xFF77
ROW = 0x0700
EDGE = 0x0800
PEAK = (0x3777, 0x5777, 0x6777)
FAVORITE = (55, 87, 103)


def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b


def down(mask):
    child = mask
    while True:
        yield child
        if child == 0:
            return
        child = (child - 1) & mask


def measured_game(n, top):
    """Threshold k+1 survives if every permitted reply loses a cell
    with a child surviving threshold k. Test all sizes, not only n+1.
    """
    need = {w: sum(1 << (n * i + j) for i, j in product(range(n), repeat=2)
                   if w >> i & 1 and w >> (n+j) & 1)
            for w in range(1 << (2*n)) if w.bit_count() > n}
    menu = {m: {w for w, rectangle in need.items() if rectangle & m == rectangle}
            for m in down(top)}
    cost = dict.fromkeys(menu, 0)
    layer = {m for m, a in menu.items() if a}
    while layer:
        for m in layer:
            cost[m] += 1
        layer = {m for m in layer
                 if all(any(m ^ e in layer for e in bits(need[w])) for w in menu[m])}
    for x, words in menu.items():
        assert all(cost[x ^ b] <= cost[x] for b in bits(x))
        assert all(any(cost[x ^ b] + 1 >= cost[x] for b in bits(need[w]))
                   for w in words)
    return need, menu, cost


def fixed_row(x, on):
    return ROW + on * EDGE + sum(1 << (4 * (0, 1, 3)[i] + j)
                                 for i, j in product(range(3), repeat=2)
                                 if x >> (3*i+j) & 1)


def reduce_word(w):
    # Row 2 and column 3 are the inserted vertices.
    if w & 128:
        assert w == 244
        return 0
    return (w & 3) + ((w & 120) >> 1)


def cores(x, menu, cost):
    return set.intersection(*(menu[y] for y in down(x) if cost[y] == cost[x]))


def check_local():
    _, small, p = measured_game(3, 511)
    _, large, q = measured_game(4, ROOT)
    raw = full = 0
    for x, z in product(range(512), (0, 1)):
        y = fixed_row(x, z)
        assert not y & ~ROOT
        image = {reduce_word(w) for w in large[y]}
        assert image == small[x] | ({0} if z else set())
        assert q[y] == p[x] + z
        raw += len(large[y])
        full += sum(w.bit_count() > 5 for w in large[y])
    # Include all lower cones where the three pins can be removed.
    changes = Counter()
    for x in down(0x7777):
        on = int(x & ROW == ROW)
        assert large[x | EDGE] == large[x] | ({244} if on else set())
        assert q[x | EDGE] - q[x] == on
        changes[on] += 1
    assert changes == {1: 512, 0: 3584}
    assert q[0x800] == 0 and q[0x3377] == q[0x3b77] == 4
    # The fixed row is not enough when the additional column has two contacts.
    assert q[0xf777] == q[ROOT] == 6 and 244 in large[ROOT]
    assert cores(ROOT, large, q) == {124}
    assert sum(q[m] == 6 for m in down(ROOT)) == 12
    peaks = [511 ^ b for b in (256, 128, 64)]
    for m, f, x in zip(PEAK, FAVORITE, peaks, strict=True):
        assert fixed_row(x, 0) == m and p[x] == 4
        assert cores(x, small, p) == {reduce_word(f)}
        for on in (0, 1):
            assert cores(m + on*EDGE, large, q) == {f} | ({244} if on else set())
            assert 124 not in large[m + on*EDGE]
    grid = {m & n for m in peaks for n in peaks}
    assert len(grid) == 6 and {p[x] for x in grid} == {4}
    lifted = tuple(fixed_row(x, z) for x, z in product(grid, (0, 1)))
    mixed = 0
    for x, y in product(lifted, repeat=2):
        b = x & y
        assert large[b] == large[x] & large[y]
        assert bool(b & EDGE) == (244 in large[b])
        if b in lifted:
            assert q[b] == 4 + (244 in large[b])
        else:
            # Intersecting all three peaks can lose price.
            assert b in (0x0777, 0x0f77) and q[b] == 3 + int(bool(b & EDGE))
        mixed += 1
    print('Companion reports, fixed row, overfull, lifted meets',
          sum(map(len, large.values())), raw, full, mixed)
    print('Three-side favorites, 4-side singleton, gains',
          tuple(map(reduce_word, FAVORITE)), 244, dict(changes))
    return sorted(lifted) + [ROOT], large


def raw_menu(t):
    """Enumerate every whole (9+t)-set against the cross permissions."""
    n = 8 + t
    tag = [0]*4 + [1]*4 + list(range(2, 2+t))
    for chosen in combinations(range(2*n), n+1):
        rows = tuple(i for i in chosen if i < n)
        cols = tuple(i-n for i in chosen if i >= n)
        if any(tag[i] < tag[j] for i, j in product(rows, cols)):
            continue
        # Decode solely from selected vertices, independently of activation.
        k = min(tag[i] for i in rows)
        assert k == max(tag[j] for j in cols)
        word = sum(1 << i for i in chosen)
        if k < 2:
            local = ((word >> (4*k)) & 15) + 16*((word >> (n+4*k)) & 15)
            assert local.bit_count() >= 5
            want = sum(1 << (4*(i%4)+j%4) for i, j in product(rows, cols)
                       if tag[i] == tag[j] == k)
        else:
            local, want = 1, 1
        yield word, k, local, want


def check_numbered(active, menu):
    # Include uncompressed ROOT and all twelve settings of the six masks.
    for t in (0, 1, 2):
        table = list(raw_menu(t))
        families = {}
        overfull = total = 0
        for a, b, s in product(active, active, range(1 << t)):
            hosts = [a, b] + [(s >> i) & 1 for i in range(t)]
            words = {w: (k, v) for w, k, v, f in table if f & hosts[k] == f}
            expected = {(i, v) for i in range(2) for v in menu[hosts[i]]}
            expected.update((2+i, 1) for i in range(t) if s >> i & 1)
            assert set(words.values()) == expected
            total += len(words)
            overfull += sum(v.bit_count() > 5 for k, v in words.values())
            families[a, b, s] = words
        # Compare both directions of installing the two internal contacts.
        # Switches and old replies are distinguished by full numerical words.
        forced = voluntary = 0
        for (a, b, s), words in families.items():
            if ROOT in (a, b):
                continue
            for k, mask in enumerate((a, b)):
                if not mask & EDGE:
                    continue
                after = families[a ^ (EDGE if k == 0 else 0),
                                 b ^ (EDGE if k == 1 else 0), s]
                assert after.items() <= words.items()
                gone = words.keys() - after.keys()
                assert len(gone) == 1 and words[next(iter(gone))] == (k, 244)
                forced += len(after)
                voluntary += len(after)*(len(after)-1)
        print('External, settings, reports, overfull, forced/voluntary changes',
              t, len(families), total, overfull, forced, voluntary)
        if t == 1:
            u = families[0x3f77, 0x5f77, 1]
            v = families[0x3777, 0x5f77, 1]
            old = next(w for w in u if u[w] == (0, 55))
            new = next(w for w in v if v[w] == (1, 87))
            assert old in v and new in u
            print('Both reports legal at both inputs', hex(old), hex(new))


def contacts():
    """The law concerns peak/meet and meet/meet restrictions only."""
    for j in range(3):
        yield j, j+3
    for offset in (0, 3):
        for j, k in combinations(range(3), 2):
            yield offset+j, offset+k


def check_sources():
    """Include two genuine singleton blocks plus the two internal switches.

    A color of a corner is either direct (0) or the identity of a missing bit
    supplying its own previous setting. No common choice is required.
    """
    edges = tuple(contacts())
    connected = Counter()
    for mask in range(1 << 9):
        if (mask & 7).bit_count() < 2:
            continue
        if any(not mask & (9 << j) for j in range(3, 6)):
            continue
        high = [e for i, e in enumerate(edges) if mask >> i & 1]
        # Equalities propagate on the whole connected high incidence graph.
        live = {v for e in high for v in e}
        reached = {min(live)}
        for i in range(6):
            for x, y in high:
                if x in reached or y in reached:
                    reached.update((x, y))
        assert reached == live and len(live) >= 5
        assert all(sum(i//3 == r for i in live) >= 2 for r in (0, 1))
        assert sum(j in live and j+3 in live for j in range(3)) >= 2
        connected[tuple(sorted(set(range(6)) - live))] += 1
    # Factor out the incidence patterns. The upper reports at a touched corner
    # must name the common current switch. All its cheap meets lose that word.
    checked = carried = newly = varied = 0
    for s in range(1, 16):
        for x in bits(s):
            t = s ^ x
            for origin in product((0, *bits(15 ^ s)), repeat=6):
                varied += len(set(origin) - {0}) >= 2
                for j in set(origin) - {0}:
                    upper = s | j
                    assert upper ^ x == t | j and x != j
                    before = 8 + upper.bit_count()
                    # Legal predecessors can drop more only below the child floor.
                    assert before - 1 == 8 + (t | j).bit_count()
                for isolated, multiplicity in connected.items():
                    after = list(origin)
                    if isolated:
                        after[isolated[0]] = x
                    assert all(not j & t for j in after)
                    carried += multiplicity*sum(bool(j) and j != x for j in after)
                    newly += multiplicity*len(isolated)
                    checked += multiplicity
    assert sum(connected.values()) == 108
    print('High patterns, transitions, carried, newly supplied, varied origins',
          dict(connected), checked, carried, newly, varied)


def competing_predecessors():
    """Two distinct earlier masks can require disjoint maximizing moves."""
    need, menu, cost = measured_game(2, 15)
    current, a, b, word = 3, 7, 11, 13
    assert [cost[u] for u in (current, a, b, a | b)] == [1, 2, 2, 3]
    assert all(word in menu[u] for u in (current, a, b))
    options = [{e for e in bits(need[word]) if cost[m ^ e] == cost[m]-1}
               for m in (current, a, b)]
    assert options == [{1, 2}, {2}, {1}]
    print('Opposing exact unit moves', options)


if __name__ == '__main__':
    active, menu = check_local()
    check_numbered(active, menu)
    check_sources()
    competing_predecessors()
