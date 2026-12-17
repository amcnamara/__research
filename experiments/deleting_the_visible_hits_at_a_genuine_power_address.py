"""Projected coverage at a cut, without a full-rank condition on the answer.

The solver reads only the old arity and signed ternaries. It groups repeated
supports as before, omitting choices unavailable in a group. The signed test
uses the verified word and the actual generating data after search.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from contracting_the_unseen_choices_in_a_genuine_address_reader import (
    basis, clear, columns, exterior, frame, holds, indexed, insert,
    meeting, network, read, signed, support, table,
)


def span(vs):
    ans = [0]
    for v in vs:
        ans.extend([x ^ v for x in ans])
    return ans


def covers(piv, vs):
    return all(not clear(piv, v)[0] for v in vs)


def large_spaces(w, limit):
    """Candidate G of codimension at most limit in w, in its own coordinates."""
    yield w
    all_rows = range(1, 1 << len(w))
    seen = set()
    for g in range(1, min(limit, len(w))+1):
        for tests in combinations(all_rows, g):
            if len(frame(tests)) != g:
                continue
            key = frozenset(span(tests))
            if key in seen:
                continue
            seen.add(key)
            piv = {}
            rows = []
            for j, v in enumerate(w):
                tag = sum(((t >> j) & 1) << i for i, t in enumerate(tests))
                d = insert(piv, tag, v)
                if d is not None:
                    rows.append(d)
            assert len(rows) == len(w)-g
            yield tuple(rows)


def parts(p, q, h):
    """Return targets internal to P, and left parts of crossed targets."""
    hp = tuple(meeting(h, p))
    known = frame(hp + tuple(meeting(h, q)))
    proj = frame(q)
    for a in p:
        insert(proj, a, a)
    cross = []
    for v in h:
        if insert(known, v) is None:
            r, x = clear(proj, v)
            assert not r
            cross.append(x)
    return hp, cross


def compress(entries, p, q, h, limit, cap, stats):
    w = tuple(meeting(p, q))
    hp, cross = parts(p, q, h)
    stats["width"] = max(stats["width"], len(w))
    stats["cross"] = max(stats["cross"], len(cross))
    compulsory = tuple(meeting(w, h))
    piv = frame(compulsory)
    free = tuple(v for v in w if insert(piv, v) is None)
    cost = len(w)+min(len(free), limit)*(len(free)+len(cross))
    stats["cost"] = max(stats["cost"], cost)
    if cost > cap:
        stats["cutoff"] += 1
        return []
    keep = set()
    overlaps = [meeting(s, q) for s, _ in entries]
    for space in large_spaces(free, limit):
        sub = compulsory+space
        gf = indexed(sub)
        pivots = {}
        for i, ((s, _), d) in enumerate(zip(entries, overlaps, strict=True)):
            if not covers(gf, d):
                continue
            tag = frame(s+sub)
            if not covers(tag, hp):
                continue
            for v in w:
                insert(tag, v, v)
            pairs = [clear(tag, x) for x in cross]
            if any(a for a, _ in pairs):
                continue
            # The tagged remainder is the unique residue modulo sub.
            key = tuple(clear(gf, a)[0] for _, a in pairs)
            stats["nonzero"] += bool(any(key))
            line = exterior(gf, d)
            if insert(pivots.setdefault(key, {}), line) is None:
                keep.add(i)
            else:
                stats["combined"] += 1
    stats["peak"] = max(stats["peak"], len(keep))
    return [entries[i] for i in sorted(keep)]


def search(groups, h, limit=2, cap=20):
    # List of groups. Each group has pairs (selected columns, labels).
    dirs = [basis(v for vs, _ in group for v in vs) for group in groups]
    stats = Counter(target=len(h))
    suffix = [()]
    for d in reversed(dirs):
        suffix.append(basis(suffix[-1]+d))
    p = ()
    if not covers(frame(suffix.pop()), h):
        stats["impossible"] += 1
        return None, stats
    entries = [((), ())]
    for group, part in zip(groups, dirs, strict=True):
        p = basis(p+part)
        q = suffix.pop()
        new = [(basis(s+vs), word+choice)
               for s, word in entries for vs, choice in group]
        stats["tried"] += len(new)
        entries = compress(new, p, q, h, limit, cap, stats)
        if not entries:
            return None, stats
    s, word = entries[0]
    assert covers(frame(s), h)
    stats["deficit"] = len(p)-len(s)
    return word, stats


def hit(v, col):
    return tuple(1 << j for j in support(col[v]))


def recover(n, rows, limit=1, cap=20):
    reg, groups = table(rows)
    visible = {v for vs, _ in groups for v in vs}
    hidden = sorted(set(range(1, n+1)) - visible)
    col = columns(n, reg)
    un = [col[v] ^ col[-v] for v in hidden]
    base = frame(un)
    if len(base) != len(un):
        return None, Counter(dependent=1)

    def proj(x):
        return clear(base, x)[0]

    goal = [proj(col[v]) for v in hidden]
    goal.extend(proj(1 << i) for i, c in enumerate(reg)
                if all(abs(v) in visible for v in c))
    opts = [[(basis(proj(v) for lit in word for v in hit(lit, col)), word)
             for word in choices] for _, choices in groups]
    word, st = search(opts, basis(goal), limit, cap)
    st["hidden"] = len(hidden)
    if word is None:
        return None, st
    piv = base.copy()
    extra = [v for lit in word for v in hit(lit, col) if insert(piv, v) is None]
    x = sum(1 << (j-1) for j in word if j > 0)
    for j, var in enumerate(hidden):
        fix = frame(un[:j]+un[j+1:]+extra)
        if clear(fix, col[var])[0]:
            x |= 1 << (var-1)
    return (x if holds(rows, x) else None), st


def equal(lanes, length, seed):
    # Two allowed local words. A terminal specifies which one.
    rng = Random(seed)
    n = lanes*length*3
    rows = []
    cells = []
    sol = set()
    for j in range(lanes*length):
        a, b, c = [3*j+i for i in (1, 2, 3)]
        sol.add(a)
        cells.append((a, b, c))
        for f in range(8):
            if f not in (1, 4):
                rows.append(tuple(-v if f >> k & 1 else v
                                  for k, v in enumerate((a, b, c))))
    x, y, z = n+1, n+2, n+3
    n += 3
    for f in range(1, 8):
        rows.append(tuple(-v if f >> k & 1 else v for k, v in enumerate((x, y, z))))
    for j, (a, _, _) in enumerate(cells):
        if j+lanes >= len(cells):
            rows.append((a, x, y))
            continue
        n += 1
        sol.add(n)
        for v, b, c in (cells[j], cells[j+lanes]):
            rows.extend([(n, b, c), (-n, v, b)])
    flips = [1]+[rng.choice([-1, 1]) for _ in range(n)]
    rng.shuffle(rows)
    truth = sum(1 << (i-1) for i in range(1, n+1) if (flips[i] > 0) == (i in sol))
    return n, [tuple(v*flips[abs(v)] for v in row) for row in rows], truth


def arbitrary(g, d):
    # The d matching targets use independently chosen g-bit offsets.
    left = [1 << (g+i) for i in range(d)]
    right = [x << d for x in left]
    targets = [x ^ y for x, y in zip(left, right, strict=True)]
    groups = [[((v ^ j,), (j,)) for j in range(1 << g)] for v in left+right]
    word, st = search(groups, targets, g, 40)
    assert word[:d] == word[d:]
    assert st["peak"] == (1 << (g*d))
    assert st["width"] == g and st["cross"] == d
    return st


def matrices():
    rng = Random(34654)
    hist = Counter()
    for _ in range(384):
        n = rng.randrange(5, 8)
        choices = [tuple(basis(rng.randrange(1 << n) for _ in range(rng.choice([0, 1, 1])))
                         for _ in range(2)) for _ in range(rng.randrange(3, 7))]
        goal = basis(rng.randrange(1 << n) for _ in range(rng.randrange(1, 3)))
        groups = [[(part, (i,)) for i, part in enumerate(row)] for row in choices]
        cuts = []
        whole = [basis(row[0]+row[1]) for row in choices]
        for j in range(1, len(groups)):
            p = basis(v for vs in whole[:j] for v in vs)
            q = basis(v for vs in whole[j:] for v in vs)
            cuts.append(meeting(p, q))
        feasible = {}
        for w in product((0, 1), repeat=len(groups)):
            s = tuple(x for i, j in enumerate(w) for x in choices[i][j])
            if covers(frame(s), goal):
                feasible[w] = max(len(frame(s+tuple(cut)))-len(frame(s)) for cut in cuts)
        if feasible:
            limit = min(feasible.values())
            hist[limit] += 1
        else:
            limit = 1
            hist["no"] += 1
        w, _ = search(groups, goal, limit, 100)
        assert (w in feasible if feasible else w is None)
    print("matrix controls", hist)


def residual(n, rows):
    reg, groups = table(rows)
    visible = {i for vs, _ in groups for i in vs}
    hidden = sorted(set(range(1, n+1)) - visible)
    words = [x for x in range(1 << n) if holds(rows, x)]
    y, _ = recover(n, rows, limit=6, cap=100)
    assert y is None or y in words
    if len(words) != 1:
        return "no" if not words else "multi"
    x = words[0]
    vis = {v if x >> (v-1) & 1 else -v for v in visible}
    col = columns(n, [c for c in reg if vis.isdisjoint(c)])
    rank = len(frame(col[v*s] for v in hidden for s in (-1, 1)))
    assert (x == y) == (rank == len(hidden))
    return "covered" if x == y else "outside"


def instances():
    rng = Random(553)
    hist = Counter()
    for i in range(600):
        n = 7
        tested = [(1, 2, 3)] + ([(4, 5, 6)] if i % 3 else [])
        rows = []
        for group in tested:
            for j in rng.sample(range(8), rng.randrange(4, 8)):
                rows.append(tuple(-v if j >> d & 1 else v for d, v in enumerate(group)))
        rest = [t for t in combinations(range(1, n+1), 3) if t not in tested]
        for g in rng.sample(rest, rng.randrange(3, 7)):
            rows.append(tuple(v*rng.choice([-1, 1]) for v in g))
        hist[residual(n, rows)] += 1
    print("old controls", hist)


def run():
    matrices()
    instances()
    print("general split", arbitrary(3, 3))
    for r in (1, 2, 3):
        n, f, x = equal(r, 22, 0)
        assert read(n, f)[0] is None
        assert recover(n, f, 0)[0] is None
        y, st = recover(n, f, r, 40)
        assert y == x and st["peak"] == 2**r
        assert st["width"] == st["cross"] == r
        assert st["deficit"] == 21*r
        print("links", n, len(f), st, flush=True)
    for seed, dense in [(143, True), (0, False)]:
        if dense:
            n, f, extra, x = network(2, 4, seed, True)
            f.append(extra)
        else:
            n, f, x = equal(2, 11, seed)
            assert recover(n, f, 0)[0] is None
        assert read(n, f)[0] is None
        y, st = recover(n, f, 2)
        assert x == y
        print("reader", n, len(f), st, flush=True)
        signed(n, f, y, seed+3111)


if __name__ == "__main__":
    run()
