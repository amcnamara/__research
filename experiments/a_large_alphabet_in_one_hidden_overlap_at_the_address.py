"""A table relation in a hidden active rank test on genuine pairs.

All supplied data are constructed by the reduction. The solver uses an
ordered visible program, not the input relations or their solutions.
"""

from collections import Counter
from itertools import combinations, product
from random import Random

from contracting_the_unseen_choices_in_a_genuine_address_reader import (
    basis, clear, columns, frame, holds, indexed, insert, meeting, signed,
)


def group(domains, predicates, seed):
    """Digit numbers start at 1. Each scope has one to three sites."""
    rng = Random(seed)
    n = 0
    tracks, pads = [], []
    clauses = []

    def allocate(count):
        nonlocal n
        start = n+1
        n += count
        return list(range(start, n+1))

    def zero(names):
        for f in range(1, 8):
            clauses.append(tuple(-v if f >> i & 1 else v for i, v in enumerate(names)))

    for size in domains:
        q = allocate(4*size+1)
        a = allocate(2*size)
        for j in range(4*size):
            t = a[2*(j//4)+j%2]
            clauses.append((-q[j], q[j+1], t))
        tracks.append(q)
        pads.append(a)
    h = n
    blocks = []
    fixed = []
    for pad in pads:
        for i in range(0, len(pad), 2):
            x, y, z = allocate(3)
            zero((x, y, z))
            fixed.extend((-x, -y, -z))
            clauses.extend([(-pad[i], x, y), (-pad[i+1], x, z)])
    blocks.append([tuple(fixed)])
    for cells, relation in predicates:
        assert 1 <= len(cells) == len(set(cells)) <= 3
        x, y, z = allocate(3)
        zero((x, y, z))
        groups = []
        for i in cells:
            q, a = tracks[i], pads[i]
            flags = allocate(domains[i])
            seen = allocate(domains[i])
            groups.append((flags, seen))
            prev = x
            for j, (flag, after) in enumerate(zip(flags, seen, strict=True), 1):
                clauses.extend([(prev, flag, -after), (-prev, after, y),
                                (-flag, after, y), (-prev, -flag, y)])
                clauses.extend([(q[4*j], -flag, z), (-q[4*j-1], a[2*j-1], -flag)])
                prev = after
            clauses.append((prev, x, z))
        block = []
        for values in product(*(range(1, 1+domains[i]) for i in cells)):
            if values not in relation:
                bad = tuple(-g[v-1] for v, (g, _) in zip(values, groups, strict=True))
                clauses.append(bad+(x, y)[:3-len(bad)])
                continue
            word = [-x, -y, -z]
            for v, (flags, seen) in zip(values, groups, strict=True):
                word.extend(w if j == v else -w for j, w in enumerate(flags, 1))
                word.extend(w if j >= v else -w for j, w in enumerate(seen, 1))
            block.append(tuple(word))
        assert block
        blocks.append(block)
    flip = [1]+[rng.choice([-1, 1]) for _ in range(n)]

    def rename(row):
        return tuple(v*flip[abs(v)] for v in row)

    rng.shuffle(clauses)
    return n, h, [rename(c) for c in clauses], [[rename(w) for w in b] for b in blocks]


def rank_solve(n, h, clauses, blocks, cap=65536):
    # No scope list, track order, choices, or orientations used here.
    which = {}
    for j, block in enumerate(blocks):
        for v in block[0]:
            assert h < abs(v) <= n and abs(v) not in which
            which[abs(v)] = j
    assert len(which) == n-h
    base, links = [], [[] for _ in blocks]
    for c in clauses:
        assert len(set(map(abs, c))) == 3
        vis = [v for v in c if abs(v) > h]
        j = {which[abs(v)] for v in vis}
        assert len(j) <= 1
        if len(vis) == 3:
            assert all(not set(w).isdisjoint(c) for w in blocks[next(iter(j))])
            continue
        a = sum(1 << (abs(v)-1) for v in c if abs(v) <= h)
        b = sum(1 << (2*abs(v)-2+(v < 0)) for v in c if abs(v) <= h)
        if vis:
            links[next(iter(j))].append((vis, a, b))
        else:
            base.append((a, b))
    f = frame(a for a, _ in base)
    assert len(f) == len(base) == len(frame(b for _, b in base))
    assert all(len(set(map(abs, a)) & set(map(abs, b))) <= 1
               for a, b in combinations([c for c in clauses if max(map(abs, c)) <= h], 2))
    projected = []
    for block, rows in zip(blocks, links, strict=True):
        union = basis(clear(f, a)[0] for _, a, _ in rows)
        for w in block:
            active = [clear(f, a)[0] for vis, a, _ in rows if set(w).isdisjoint(vis)]
            assert len(frame(active)) == len(union)
        projected.append(union)
    suffix = [()]
    for vs in reversed(projected):
        suffix.append(basis(vs+suffix[-1]))
    assert len(suffix.pop()) == h-len(f)
    p = ()
    states = [tuple()]
    st = Counter(core=len(f), hidden=h)
    for k, block in enumerate(blocks):
        p = basis(p+projected[k])
        w = meeting(p, suffix.pop())
        st["width"] = max(st["width"], len(w))
        keep = {}
        for before, choice in product(states, block):
            st["tried"] += 1
            full = before+choice
            pos = set(full)
            rows = base+[(a, b) for part in links[:k+1] for v, a, b in part if pos.isdisjoint(v)]
            piv = {}
            if any(insert(piv, a, b) for a, b in rows):
                st["bad"] += 1
                continue
            key = []
            for x in w:
                r, t = clear(piv, x)
                assert not r
                key.append(t)
            keep.setdefault(tuple(key), full)
            if len(keep) > cap:
                st["cutoff"] += 1
                return None, st
        st["peak"] = max(st["peak"], len(keep))
        states = list(keep.values())
    if not states:
        return None, st
    active = [c for c in clauses if set(states[0]).isdisjoint(c)]
    m = columns(n, active)
    piv = indexed([m[v] ^ m[-v] for v in range(1, h+1)])
    out = sum(1 << (i-1) for i in states[0] if i > 0)
    for j in range(h):
        r, t = clear(piv, m[j+1])
        assert not r
        if t >> j & 1:
            out |= 1 << j
    return (out if holds(clauses, out) else None), st


def identities(size, colors):
    # Full unary requests in two rounds. Every prefix has a distinct completion.
    all_values = {(i,) for i in range(1, size+1)}
    scope = [((i,), all_values) for i in range(colors)]*2
    n, h, f, b = group([size]*colors, scope, 8)
    out, stats = rank_solve(n, h, f, b)
    assert out is not None and stats["width"] == colors
    assert stats["peak"] == size**colors
    print("all digits", size, colors, n, stats, flush=True)


def exact_pairs():
    for size in (2, 3, 4):
        vals = set(product(range(1, size+1), repeat=2))
        n, h, f, b = group([size]*2, [((0, 1), vals)]*2, 7)
        passed = 0
        for i, j in product(range(size*size), repeat=2):
            chosen = [b[0], [b[1][i]], [b[2][j]]]
            # Keep the original program for the all-rows verifier. All local
            # constraints still hold, so the single-word restriction is sound.
            out, st = rank_solve(n, h, f, chosen)
            assert (out is not None) == (i == j)
            assert st["bad"] == int(i != j)
            passed += int(out is not None)
        print("two requests", size, size**4, passed)


def move(size, target, seed):
    full = set(product(range(1, size+1), repeat=2))
    diag = {(j, j) for j in range(1, size+1)}
    others = [j for j in range(1, size+1) if j != target]
    pi = set(zip(others, others[1:]+others[:1], strict=True))
    if target:
        pi.add((target, target))
    cases = [((0, 1), r) for r in (full, diag, pi)]
    n, h, f, b = group([size]*2, cases, seed)
    out, stats = rank_solve(n, h, f, b)
    assert stats["peak"] == size**2 and stats["width"] == 2
    assert (out is None) == (target == 0)
    low, check = rank_solve(n, h, f, b, size**2-1)
    assert low is None and check["cutoff"] == 1
    print("active", target, n, len(f), stats, flush=True)
    return n, f, out


def surplus():
    for size in [2, 3, 5, 11, 16]:
        all_values = {(i,) for i in range(1, size+1)}
        n, h, clauses, blocks = group([size], [((0,), all_values)]*size, 12)
        for k in range(size):
            chosen = set(blocks[0][0])
            for i in range(size):
                chosen.update(blocks[i+1][min(i, k)])
            rest = [c for c in clauses if chosen.isdisjoint(c)]
            col = columns(n, rest)
            d = len(frame(col[j] for i in range(1, h+1) for j in [i, -i]))
            assert d == h+k
        print("independent", size, h, d-h)


def run():
    exact_pairs()
    for size, k in [(32, 1), (5, 3), (3, 5)]:
        identities(size, k)
    move(3, 0, 88)
    for seed, target in [(91, 1), (600, 3)]:
        n, f, word = move(3, target, seed)
        signed(n, f, word, seed+500)
    surplus()


if __name__ == "__main__":
    run()
