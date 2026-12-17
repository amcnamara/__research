"""Erase visible hits, using short signed intersections in the remaining rows.

Only the old arity and ternaries go to solve. No given visible word,
hidden literals, order of critical rows, or address.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from contracting_the_unseen_choices_in_a_genuine_address_reader import (
    basis, clear, columns, exterior, frame, holds, indexed, insert,
    meeting, signed, table,
)
from deleting_the_visible_hits_at_a_genuine_power_address import (
    equal, recover, search, span, hit,
)


def mat(rows):
    uns = {}
    sig = {}
    for j, row in rows.items():
        uns[j] = sum(1 << (abs(v)-1) for v in row)
        sig[j] = sum(1 << (2*abs(v)-2+(v < 0)) for v in row)
    return uns, sig


def unsigned(x):
    return 1 << (abs(x)-1)


def cut(names, n, reg, hidden, words, st, cap):
    vis = set(range(1, n+1))-hidden
    unseen = vis-names
    left, right, both = [], [], []
    rows = {}
    total = len(hidden)
    for j, row in enumerate(reg):
        vs = {abs(v) for v in row}
        assert vs & vis
        rows[j] = tuple(v for v in row if abs(v) in hidden)
        if vs.isdisjoint(unseen):
            left.append(j)
        elif vs.isdisjoint(names):
            right.append(j)
        else:
            both.append(j)
    u, _ = mat(rows)
    b = basis(u[j] for j in left)
    c = basis(u[j] for j in right)
    w = len(both)-total+len(b)+len(c)
    st["width"] = max(st["width"], w)
    if w > cap:
        st["refused"] += 1
        return []
    force = []
    free = []
    for j in both:
        base = frame(b+c+tuple(u[i] for i in both if i != j))
        (free if not clear(base, u[j])[0] else force).append(j)
    loss = len(both)+len(frame(b+c))-total
    assert len(free) <= 2*loss <= 2*w
    st["mandatory"] = max(st["mandatory"], len(force))
    st["optional"] = max(st["optional"], len(free))
    hits = [{j for j, row in enumerate(reg) if not z.isdisjoint(row)}
            for z in map(set, words)]
    kept = set()
    for active in product([False, True], repeat=len(free)):
        mixed = force+[j for j, k in zip(free, active, strict=True) if k]
        full = left+mixed
        p = basis(u[j] for j in full)
        if len(frame(p+c)) != total:
            continue
        overlap = meeting(p, c)
        assert len(overlap) <= w
        short = 0
        for v in span(overlap):
            if v.bit_count() <= 2:
                short |= v
        z = sorted(i for i in hidden if short & unsigned(i))
        assert len(z) <= 2*w
        st["pinned"] = max(st["pinned"], len(z))
        for signs in product([1, -1], repeat=len(z)):
            pins = set(v*s for v, s in zip(z, signs, strict=True))
            residue = {j: tuple(v for v in rows[j] if -v not in pins)
                       for j in full+right if pins.isdisjoint(rows[j])}
            us, ss = mat(residue)
            target = total-len(z)
            p1 = basis(us[j] for j in full if j in residue)
            q1 = basis(us[j] for j in right if j in residue)
            if len(frame(p1+q1)) != target:
                continue
            check = indexed(meeting(p1, q1))
            assert len(check) <= w + len(z)
            st["exterior"] = max(st["exterior"], len(check))
            reps = {}
            for i, hit in enumerate(hits):
                st["tried"] += 1
                if any(j in hit for j in mixed):
                    continue
                act = [j for j in full if j in residue and j not in hit]
                if any(not us[j] for j in act):
                    continue
                s = basis(us[j] for j in act)
                if len(frame(ss[j] for j in act)) != len(s):
                    continue
                if len(frame(s+q1)) != target:
                    continue
                key = tuple(j in hit for j in free)
                v = exterior(check, meeting(s, q1))
                if insert(reps.setdefault(key, {}), v) is None:
                    kept.add(i)
                else:
                    st["combined"] += 1
    st["peak"] = max(st["peak"], len(kept))
    return [words[j] for j in sorted(kept)]


def program(formula):
    reg, groups = table(formula)
    if not groups:
        return reg, groups, []
    first = set(groups[0][0])
    adjunct = []
    rest = []
    visible = set().union(*(set(g) for g, _ in groups))
    for c in reg:
        signs = set(map(abs, c))
        if signs <= visible and len(signs & first) == 1 and any(
                signs-first <= set(g) for g, _ in groups[1:]):
            adjunct.append(c)
        else:
            rest.append(c)
    return rest, groups, adjunct


def solve(n, formula, cap=8):
    reg, groups, adjunct = program(formula)
    visible = {i for g, _ in groups for i in g}
    hidden = set(range(1, n+1))-visible
    assert all(any(abs(i) in visible for i in row) for row in reg)
    col = columns(n, reg)
    st = Counter(hidden=len(hidden))
    if len(frame(col[i] ^ col[-i] for i in hidden)) != len(hidden):
        st["singular"] += 1
        return None, st
    words = [()]
    seen = set()
    for group, options in groups:
        seen.update(group)
        states = defaultdict(list)
        for s in words:
            for w in options:
                sw = s+w
                if all(not set(map(abs, c)) <= seen or not set(sw).isdisjoint(c)
                       for c in adjunct):
                    states[sw[:3] if adjunct else ()].append(sw)
        words = []
        for pool in states.values():
            words += cut(seen, n, reg, hidden, pool, st, cap)
        if not words:
            return None, st
    for word in words:
        rest = [c for c in reg if set(word).isdisjoint(c)]
        b = columns(n, rest)
        piv = indexed([b[i] ^ b[-i] for i in sorted(hidden)])
        ans = sum(unsigned(v) for v in word if v > 0)
        for j, v in enumerate(sorted(hidden)):
            r, s = clear(piv, b[v])
            assert r == 0
            if s & (1 << j):
                ans |= unsigned(v)
        if holds(formula, ans):
            return ans, st
    return None, st


def bridge(count, seed):
    n, rows, x = equal(1, 2, seed)
    rng = Random(seed+3421)

    def true(i):
        return i if x >> (i-1) & 1 else -i

    a, b, c, d, e, f = (true(i)*s for i, s in enumerate((1, -1, -1, 1, -1, -1), 1))
    for _ in range(count):
        p, q, r = [(n+j)*rng.choice([1, -1]) for j in range(1, 4)]
        n += 3
        rows.extend([(p, b, c), (-p, a, b), (q, -p, f), (q, p, d), (r, b, e)])
        x |= sum(unsigned(v) for v in (p, q, r) if v > 0)
    rng.shuffle(rows)
    assert holds(rows, x)
    return n, rows, x


def paths(m, seed):
    rng = Random(seed)
    # b=0 always. c is complementary to a. Prefer a=1.
    triples = [tuple(range(3*j+1, 3*j+4)) for j in range(m+3)]
    rows = []
    for group in triples[:-1]:
        for f in range(8):
            if f not in (1, 4):
                rows.append(tuple(-v if f >> i & 1 else v for i, v in enumerate(group)))
    x, y, _ = triples[-1]
    for f in range(1, 8):
        rows.append(tuple(-v if f >> i & 1 else v for i, v in enumerate(triples[-1])))
    u = list(range(3*len(triples)+1, 3*len(triples)+m+2))
    v = [None]+list(range(u[-1]+1, u[-1]+m+1))
    z = v[-1]+1
    a0, b0, c0 = triples[0]
    rows += [(-u[0], b0, c0), (-u[0], b0, a0),
             (z, b0, c0), (u[m], -z, a0)]
    for i in range(1, m+1):
        a, b, c = triples[i]
        rows += [(-a0, a, b), (u[i-1], -v[i], b),
                 (u[i-1], -u[i], c), (v[i], -u[i], a)]
    d, e, f = triples[-2]
    rows += [(z, e, f), (z, d, e), (d, x, y)]
    true = {a for a, _, _ in triples[:-1]} | {z}
    n = z
    for j in u+v[1:]:
        n += 1
        true.add(n)
        rows += [(j, n, f), (-j, n, d)]
    n += 1
    true.add(n)
    rows += [(-z, n, f), (z, n, d)]
    flip = [1]+[rng.choice([-1, 1]) for _ in range(n)]
    w = sum(unsigned(i) for i in range(1, n+1) if (i in true) == (flip[i] == 1))
    rng.shuffle(rows)
    return n, [tuple(v*flip[abs(v)] for v in r) for r in rows], w


def primal(n, formula, bad):
    # First-state comparison. Keep only the bad choice at the first group.
    reg, groups, adjunct = program(formula)
    col = columns(n, reg)
    visible = set().union(*(set(g) for g, _ in groups))
    hidden = set(range(1, n+1))-visible
    piv = frame(col[i] ^ col[-i] for i in hidden)

    def proj(a):
        return clear(piv, a)[0]

    goal = [proj(col[i]) for i in hidden]
    goal += [proj(1 << i) for i, row in enumerate(reg) if set(map(abs, row)) <= visible]
    opts = [[(basis(proj(v) for j in word for v in hit(j, col)), word)
             for word in choices] for _, choices in groups]
    opts[0] = [(vs, word) for vs, word in opts[0] if bad in word]
    assert len(opts[0]) == 1 and all(bad in c for c in adjunct)
    return search(opts, basis(goal), 5, 2000)


def enumeration():
    hist = Counter()
    rng = Random(55311)
    for _ in range(1600):
        n = rng.choice([7, 8])
        rows = []
        for g in ((1, 2, 3), (4, 5, 6)):
            for f in rng.sample(range(8), rng.choice([5, 6, 7, 7])):
                rows.append(tuple(-v if f >> i & 1 else v for i, v in enumerate(g)))
        rest = [s for s in combinations(range(1, n+1), 3) if s[-1] > 6]
        for g in rng.sample(rest, rng.randrange(2, 10)):
            rows.append(tuple(v*rng.choice([1, -1]) for v in g))
        words = [x for x in range(1 << n) if holds(rows, x)]
        ans, st = solve(n, rows, 12)
        assert ans is None or ans in words
        assert not st["refused"]
        if len(words) != 1:
            hist["many" if words else "no"] += 1
            continue
        x = words[0]
        reg, _, _ = program(rows)
        vis = {i if unsigned(i) & x else -i for i in range(1, 7)}
        col = columns(n, [c for c in reg if vis.isdisjoint(c)])
        h = len(frame(col[j] for i in range(7, n+1) for j in (i, -i)))
        assert (ans == x) == (h == n-6)
        hist["success" if ans == x else "outside"] += 1
    print("short words", hist)


def controls():
    enumeration()
    f = [tuple(-v if a >> i & 1 else v for i, v in enumerate(g))
         for g in [(1, 2, 3), (4, 5, 6)] for a in range(1, 8)]
    f += [(7, 1, 2), (-7, 8, 1), (-9, 10, 1), (-8, 9, 4), (-10, 7, -4)]
    assert [x for x in range(1024) if holds(f, x)] == [960]
    ans, st = solve(10, f)
    assert ans == 960 and st["exterior"] == 1 and not st["pinned"]
    print("alternating cycle", st)
    for m in (1, 2, 5, 8, 11):
        n, f, x = paths(m, 7)
        ans, st = solve(n, f)
        assert ans == x and st["width"] == 2 and st["peak"] == 2
        fail, old = primal(n, f, -1 if x & 1 else 1)
        assert fail is None and old["peak"] == 1 << m and old["cross"] == m+1
        print("path", m, old["peak"], st, flush=True)
    for m in (1, 64, 160):
        n, f, x = bridge(m, 0)
        ans, st = solve(n, f)
        assert ans == x and st["width"] == 1 and st["mandatory"] == m
        assert recover(n, f, 0)[0] is None
        assert recover(n, f, 1, 200)[1]["cross"] == m+1
        print("mixed", m, st, flush=True)


def run():
    controls()
    for seed in (117, 983):
        n, f, x = paths(11, seed)
        ans, st = solve(n, f)
        assert ans == x
        print("signed", n, len(f), st, flush=True)
        signed(n, f, ans, 100+seed)


if __name__ == "__main__":
    run()
