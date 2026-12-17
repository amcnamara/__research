"""Split mixed clause rows by one temporary linear coordinate each.

Only the proper signed old ternaries and arity go to solve. The example
recognizes independent visible blocks by repeated triples of names.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from assigning_the_shared_hidden_names_across_a_genuine_cut import mat, unsigned
from contracting_the_unseen_choices_in_a_genuine_address_reader import (
    basis, clear, columns, exterior, frame, holds, indexed, insert, meeting,
    signed, support, table,
)
from deleting_the_visible_hits_at_a_genuine_power_address import span


def vec(row):
    return sum(unsigned(i) for i in row)


def components(hidden, core):
    # Disjoint wholly hidden components including isolated names.
    tag = {i: {i} for i in hidden}
    for row in core:
        cell = set().union(*(tag[abs(i)] for i in row))
        for i in cell:
            tag[i] = cell
    return {i: min(cell) for i, cell in tag.items()}


def local_supports(f, inter, hidden):
    # Include all preimages of the quotient, even those representing zero.
    old = sum(unsigned(i) for i in hidden)
    preimages = defaultdict(set)
    for count in range(3):
        for ids in combinations(sorted(hidden), count):
            preimages[clear(f, vec(ids))[0]].update(ids)
    short = set()
    for v in span(inter):
        markers = v & ~old
        if markers.bit_count() <= 3 and v & old in preimages:
            short.update(i+1 for i in support(markers))
            short.update(preimages[v & old])
    return short


def cut(n, reg, hidden, seen, words, st, cap, fine=False):
    remaining = set(range(1, n+1))-hidden-seen
    rows = {}
    base, left, right, mixed, empty = [], [], [], [], []
    markers = {}
    for j, c in enumerate(reg):
        rows[j] = tuple(i for i in c if abs(i) in hidden)
        if len(rows[j]) == 3:
            base.append(j)
        elif set(map(abs, c)).isdisjoint(remaining):
            left.append(j)
        elif set(map(abs, c)).isdisjoint(seen):
            right.append(j)
        elif rows[j]:
            markers[j] = n+j+1
            mixed.append(j)
        else:
            empty.append(j)
    tags = components(hidden, [rows[j] for j in base])
    tags.update({y: y for y in markers.values()})
    f = frame(vec(rows[j]) for j in base)
    a = [vec(rows[j]) for j in left]+[unsigned(markers[j]) for j in mixed]
    b = [vec(rows[j]) for j in right]+[unsigned(markers[j]) ^ vec(rows[j]) for j in mixed]
    a = basis(clear(f, x)[0] for x in a)
    b = basis(clear(f, x)[0] for x in b)
    inter = meeting(a, b)
    w = len(inter)+len(empty)
    st["width"] = max(st["width"], w)
    st["split"] = max(st["split"], len(mixed))
    if w > cap:
        st["over"] += 1
        return []
    short = set()
    for x in span(inter):
        here = {tags[i+1] for i in support(x)}
        if len(here) <= 5:
            short |= here
    assert len(short) <= 5*len(inter)
    if fine:
        short = local_supports(f, inter, hidden)
        tags = {i: i for i in tags}
        assert len(short-hidden) <= 3*len(inter)
    cells = [i for i in sorted(hidden) if tags[i] in short]
    track = empty+[j for j in mixed if markers[j] in short]
    st["pins"] = max(st["pins"], len(cells))
    st["tracks"] = max(st["tracks"], len(track))
    st["frozen"] = max(st["frozen"], len(base)-len(f))
    if len(cells)+w > cap:
        st["over"] += 1
        return []
    lists = defaultdict(list)
    for i, word in enumerate(words):
        lit = set(word)
        hits = {j for j, c in enumerate(reg) if not lit.isdisjoint(c)}
        if sum(j in hits for j in mixed) <= w:
            lists[tuple(j for j in track if j in hits)].append((i, hits))
    keep = set()
    for signs in product([1, -1], repeat=len(cells)):
        pins = set(v*s for v, s in zip(cells, signs, strict=True))
        tail = {j: tuple(x for x in r if -x not in pins)
                for j, r in rows.items() if pins.isdisjoint(r)}
        for key, group in lists.items():
            local = dict(tail)
            fixed = [j for j in base if j in local]
            if any(not local[j] for j in fixed):
                continue
            lc = [j for j in left if j in local]
            rc = [j for j in right+track if j not in key and j in local]
            fresh = [j for j in mixed if j not in track and j in local]
            for j in fresh:
                y = markers[j]
                # Key j is the left unit. Negative key -1-j is the right row.
                local[-1-j] = (y,)+local[j] if local[j] else (-y,)
                local[j] = (y,)
                lc.append(j)
                rc.append(-1-j)
            u, d = mat(local)
            core = frame(u[j] for j in fixed)
            residual = {j: clear(core, value)[0] for j, value in u.items()}
            target = len(hidden)-len(cells)+len(fresh)-len(core)
            p = basis(residual[j] for j in lc)
            q = basis(residual[j] for j in rc)
            if len(frame(p+q)) != target:
                continue
            shared = indexed(meeting(p, q))
            loss = len(f)-len(core)
            assert len(shared) <= w+len(cells)+loss
            if len(shared) > cap:
                st["over"] += 1
                return []
            st["drop"] = max(st["drop"], loss)
            st["trim"] = max(st["trim"], sum(len(local[j]) < 3 for j in fixed))
            st["exterior"] = max(st["exterior"], len(shared))
            reps = {}
            for i, hits in group:
                opt = [j for j in fresh if j in hits]
                for trial in range(1 << len(opt)):
                    st["tried"] += 1
                    st["extra"] += bool(trial)
                    act = [j for j in lc if j not in hits]+[opt[b] for b in support(trial)]
                    if any(not u[j] for j in act):
                        continue
                    s = basis(residual[j] for j in act)
                    if len(frame(d[j] for j in fixed+act)) != len(core)+len(s):
                        continue
                    if len(frame(s+q)) != target:
                        continue
                    if insert(reps, exterior(shared, meeting(s, q))) is None:
                        keep.add(i)
                    else:
                        st["combined"] += 1
    st["peak"] = max(st["peak"], len(keep))
    return [words[i] for i in sorted(keep)]


def solve(n, clauses, cap=16, *, fine=False):
    reg, blocks = table(clauses)
    hidden = sorted(set(range(1, n+1))-{i for g, _ in blocks for i in g})
    col = columns(n, reg)
    st = Counter(hidden=len(hidden))
    if len(frame(col[i] ^ col[-i] for i in hidden)) != len(hidden):
        return None, st
    st["core"] = sum(set(map(abs, row)) <= set(hidden) for row in reg)
    words = [()]
    seen = set()
    for g, options in blocks:
        seen.update(g)
        words = cut(n, reg, set(hidden), seen,
                    [p+w for p, w in product(words, options)], st, cap, fine)
        if not words:
            return None, st
    for word in words:
        rest = [c for c in reg if set(word).isdisjoint(c)]
        b = columns(n, rest)
        a = [b[i] ^ b[-i] for i in hidden]
        all_signed = frame(b[v] for i in hidden for v in (i, -i))
        if len(frame(a)) != len(hidden) or len(all_signed) != len(hidden):
            continue
        piv = indexed(a)
        ans = sum(unsigned(v) for v in word if v > 0)
        for j, v in enumerate(hidden):
            r, s = clear(piv, b[v])
            assert r == 0
            if s & (1 << j):
                ans |= unsigned(v)
        if holds(clauses, ans):
            return ans, st
    return None, st

def cubes(g, forbidden):
    return [tuple(-v if f >> i & 1 else v for i, v in enumerate(g)) for f in forbidden]


def chain(m, seed):
    # Two flags 1 and 4. All other visible names are false.
    rng = Random(seed)
    clauses = cubes((1, 2, 3), range(2, 8))+cubes((4, 5, 6), range(2, 8))
    n = 6
    true = {1, 4}
    optional = []
    for a, b in [(1, 4), (-1, 4), (1, -4)]:
        stop = rng.randrange(m)
        q = n+1
        clauses.append((q, 2, 3))
        for j in range(m):
            u, v, x = n+1, n+2, n+3
            clauses.append((-u, v, -x))
            if j+1 < m:
                clauses.append((-v, u+3, 2))
            else:
                clauses.append((-v, 2, 3))
            clauses.append((x, a, b) if j == stop else (x, 2, 5))
            optional.append(len(clauses)-1)
            if j <= stop:
                true.add(u)
            if j < stop:
                true.add(v)
            if j != stop:
                true.add(x)
            n += 3
    flip = [1]+[rng.choice([-1, 1]) for _ in range(n)]
    truth = sum(unsigned(i) for i in range(1, n+1) if (i in true) == (flip[i] == 1))
    clauses = [tuple(x*flip[abs(x)] for x in c) for c in clauses]
    assert holds(clauses, truth)
    proj = [vec(i for i in row if abs(i) > 6) for row in clauses]
    for j in optional:
        assert len(frame(proj[:j]+proj[j+1:])) == n-6
    rng.shuffle(clauses)
    return n, clauses, truth


def check():
    for m in [3, 4, 17, 32]:
        n, clauses, word = chain(m, 3)
        found, st = solve(n, clauses)
        assert found == word and st["split"] == 3*m and st["width"] == 3
        assert not st["pins"] and not st["tracks"] and st["extra"] and st["exterior"] == 3
        assert solve(n, clauses, 2)[0] is None
        print("chain", m, n, len(clauses), st, flush=True)

def vanished():
    # The core projects unit 7 to zero but its signed lift involves 8,9.
    pins = cubes((1, 2, 3), range(1, 8))+cubes((4, 5, 6), range(1, 8))
    core = [(7, -8, -9), (8, 10, 11), (9, 10, 11)]
    assert not clear(frame(map(vec, core)), unsigned(7))[0]
    f = pins+core+[(-10, 1, 2), (-11, 1, 2), (12, -7, 2), (12, -7, 5)]
    ans, st = solve(12, f)
    assert [x for x in range(4096) if holds(f, x)] == [ans]
    assert st["pins"] == 1 and st["width"] == 1
    print("vanished unit", ans, st)


def enumeration(fine=False):
    hist = Counter()
    rng = Random(20951)
    for n in [9, 10, 11]:
        full = (1 << (1 << n))-1
        models = {}
        for i in range(1, n+1):
            p = unsigned(i)
            models[i] = (full//((1 << p)+1)) << p
            models[-i] = full ^ models[i]
        sites = list(range(7, n+1))
        extra = [g for g in combinations(range(1, n+1), 3)
                 if g[-1] > 6 and g[0] <= 6]
        for _ in range(700):
            f = []
            for g in ((1, 2, 3), (4, 5, 6)):
                f += cubes(g, rng.sample(range(8), rng.choice([4, 6, 7, 7])))
            for choices in [list(combinations(sites, 3)), extra]:
                m = (rng.randrange(1, min(6, len(choices))+1)
                     if choices is not extra else rng.randrange(4, 25))
                for g in rng.sample(choices, m):
                    f.append(tuple(i*rng.choice([-1, 1]) for i in g))
            possible = full
            for a, b, c in f:
                possible &= models[a] | models[b] | models[c]
            found, st = solve(n, f, 24, fine=fine)
            assert not st["over"]
            assert found is None or (possible >> found & 1 and holds(f, found))
            if possible.bit_count() != 1:
                hist["many" if possible else "no"] += 1
                continue
            x = possible.bit_length()-1
            vis = {i if x & unsigned(i) else -i for i in range(1, 7)}
            cols = columns(n, [c for c in f if vis.isdisjoint(c)])
            r = len(frame(cols[v] for i in sites for v in (i, -i)))
            assert (found == x) == (r == n-6)
            if r == n-6 and st["pins"] and st["tracks"]:
                hist["pin and track"] += 1
            hist["minimal" if found == x else "excess"] += 1
    print("enumerated", hist, flush=True)


def run():
    check()
    vanished()
    enumeration()
    for seed in [106, 341]:
        n, f, word = chain(11, seed)
        found, st = solve(n, f)
        assert word == found
        print("link", seed, n, len(f), st, flush=True)
        signed(n, f, found, 100+seed)


if __name__ == "__main__":
    run()
