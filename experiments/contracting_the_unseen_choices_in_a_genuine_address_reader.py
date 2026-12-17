"""Choose some signed rows by rank, reading the rest in groups.

The test solver receives only the old arity and signed ternaries. It uses
repeated supports as groups and visits them by least unsigned name.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from choosing_several_right_sides_at_the_genuine_address import signed
from reading_the_genuine_word_by_signed_clause_rank import (
    holds, support,
)
from which_triangle_patterns_survive_at_the_genuine_address import force


def clear(piv, x, z=0):
    # Return the full linear remainder, including entries below a free bit.
    rest = 0
    while x:
        i = x.bit_length()-1
        if i in piv:
            y, w = piv[i]
            x ^= y
            z ^= w
        else:
            rest |= 1 << i
            x ^= 1 << i
    return rest, z


def insert(piv, x, z=0):
    y, w = clear(piv, x, z)
    if y:
        piv[y.bit_length()-1] = y, w
        return None
    return w


def frame(values):
    piv = {}
    for x in values:
        insert(piv, x)
    return piv


def basis(values):
    return tuple(v for v, _ in frame(values).values())


def meeting(left, right):
    piv = frame(right)
    out = []
    for x in left:
        v = insert(piv, x, x)
        if v is not None:
            out.append(v)
    assert len(frame(out)) == len(out)
    return out


def indexed(values):
    piv = {}
    for i, x in enumerate(values):
        assert insert(piv, x, 1 << i) is None
    return piv


def exterior(piv, overlap):
    """Coordinate mask of all maximal minors, with its exterior degree."""
    f = 1
    for v in overlap:
        rest, z = clear(piv, v)
        assert not rest
        g = 0
        for old in support(f):
            for i in support(z & ~old):
                g ^= 1 << (old | (1 << i))
        f = g
    assert f
    return f


def table(rows):
    groups = defaultdict(list)
    for c in rows:
        key = tuple(sorted(map(abs, c)))
        assert len(key) == len(set(key)) == 3
        groups[key].append(c)
    regular = [cs[0] for cs in groups.values() if len(cs) == 1]
    blocks = [(k, groups[k]) for k in sorted(groups) if len(groups[k]) > 1]
    assert sum(len(k) for k, _ in blocks) == len({v for k, _ in blocks for v in k})
    allowed = []
    for names, clauses in blocks:
        words = []
        for bits in product((False, True), repeat=len(names)):
            s = tuple(i if b else -i for i, b in zip(names, bits, strict=True))
            if all(any(j in s for j in row) for row in clauses):
                words.append(s)
        allowed.append((names, words))
    return regular, allowed


def columns(n, regular):
    col = {i*s: 0 for i in range(1, n+1) for s in (-1, 1)}
    for j, row in enumerate(regular):
        for i in row:
            col[i] |= 1 << j
    return col


def read(n, rows, *, cap=12, order=None):
    regular, groups = table(rows)
    if order is not None:
        assert sorted(order) == list(range(len(groups)))
        groups = [groups[j] for j in order]
    hidden = sorted(set(range(1, n+1)) - {v for g, _ in groups for v in g})
    col = columns(n, regular)
    h = len(frame(col.values()))
    un = [col[v] ^ col[-v] for v in hidden]
    base = frame(un)
    stats = Counter(rank=h, hidden=len(un))
    if len(base) < len(hidden):
        return None, stats
    d = h - len(un)
    projected = {v: clear(base, a)[0] for v, a in col.items()}
    dirs = [tuple(projected[j] for v in g for j in (v, -v)) for g, _ in groups]
    suffix = [()]
    for part in reversed(dirs):
        suffix.append(basis(part + suffix[-1]))
    if len(suffix.pop()) != d:
        stats["deficient"] += 1
        return None, stats
    left = ()
    entries = [((), ())]
    for part, (_, options) in zip(dirs, groups, strict=True):
        left = basis(left + part)
        right = suffix.pop()
        boundary = indexed(meeting(left, right))
        w = len(boundary)
        stats["width"] = max(stats["width"], w)
        if w > cap:
            stats["cutoff"] += 1
            return None, stats
        piv = {}
        out = []
        for space, signs in entries:
            for add in options:
                stats["tried"] += 1
                chosen = basis(space + tuple(projected[j] for j in add))
                if len(frame(chosen+right)) < d:
                    stats["missing"] += 1
                    continue
                overlap = meeting(chosen, right)
                v = exterior(boundary, overlap)
                if insert(piv, v) is None:
                    out.append((chosen, signs+add))
                else:
                    stats["combined"] += 1
        stats["peak"] = max(stats["peak"], len(out))
        assert len(out) <= 1 << w
        entries = out

    for space, signs in entries:
        if len(space) < d:
            continue
        # Keep a single basis complement. Change one invisible column at
        # a time on that same determinant. The other sums stay untouched.
        piv = base.copy()
        extra = [col[i] for i in signs if insert(piv, col[i]) is None]
        assert len(extra) == d
        x = sum(1 << (i-1) for i in signs if i > 0)
        for j, var in enumerate(hidden):
            other = un[:j] + un[j+1:] + extra
            hits = [len(frame(other+[col[i]])) == h for i in (var, -var)]
            assert sum(hits) == 1
            if hits[0]:
                x |= 1 << (var-1)
        if holds(rows, x):
            return x, stats
    return None, stats


def network(lanes, length, seed, dense=False):
    # Allocate later visible groups first. The reader uses no lane labels.
    assert lanes >= 1 and length >= 2
    rng = Random(seed)
    rows = []
    n = 0
    cells = {}
    truth = set()
    for layer in reversed(range(length)):
        for t in range(lanes):
            names = list(range(n+1, n+4))
            n += 3
            rng.shuffle(names)
            a, b, c = names
            truth.add(a)
            cells[t, layer] = a, b, c
            rows.extend(tuple((-j if yes else j) for j, yes in zip(names, forbidden))
                        for forbidden in product([0, 1], repeat=3) if sum(forbidden) != 1)
    x, y, z = n+1, n+2, n+3
    rows += force(x, y, z)
    n += 3
    earlier = []
    for t in range(lanes):
        for layer in range(length):
            u, v = n+1, n+2
            n += 2
            truth.update((u, v))
            if layer == 0:
                rows.extend([(u, x, y), (v, x, z)])
            else:
                _, b, c = cells[t, layer-1]
                rows.extend([(u, b, -last_u), (v, c, -last_v)])
            a, _, _ = cells[t, layer]
            if dense:
                if not earlier:
                    n += 1
                    g = n
                    truth.add(g)
                    rows.append((g, x, y))
                else:
                    g = 0
                    for src, partner in earlier:
                        n += 1
                        rows.append((n, -src, -(g or partner)))
                        truth.add(n)
                        g = n
                earlier.append((u, v))
                rows.extend([(n+1, -u, -g), (n+2, -v, -g), (a, -n-1, -n-2)])
                truth.update((n+1, n+2))
                n += 2
            else:
                rows.append((a, -u, -v))
            last_u, last_v = u, v
    a = cells[0, 0][0]
    added = (a, y, z)
    flip = [1]+[rng.choice([-1, 1]) for _ in range(n)]
    rng.shuffle(rows)
    safe = sum(1 << (i-1) for i in range(1, n+1)
               if (i in truth) == (flip[i] == 1))

    def sign(c):
        return tuple(i*flip[abs(i)] for i in c)

    return n, list(map(sign, rows)), sign(added), safe


def check(lanes, length, seed, dense=False):
    n, rows, control, x = network(lanes, length, seed, dense)
    assert holds(rows+[control], x)
    a, stats = read(n, rows)
    assert a == x
    assert stats["width"] == lanes
    assert stats["peak"] == 2**lanes
    assert stats["rank"] == n - 3 - 2*length*lanes
    augmented = rows+[control]
    b, extra = read(n, augmented)
    assert b is None and extra["deficient"] and extra["rank"] == stats["rank"]+1
    reg, _ = table(augmented)
    col = columns(n, reg)
    active = [col[i if (x >> (i-1)) & 1 else -i] for i in range(1, n+1)]
    assert len(frame(active)) == stats["rank"]
    total_rank = len(frame(columns(n, rows).values()))
    return n, rows, x, total_rank-n, stats


def direct(n, rows):
    regular, groups = table(rows)
    visible = {j for g, _ in groups for j in g}
    col = columns(n, regular)
    hidden = sorted(set(range(1, n+1)) - visible)
    un = [col[i] ^ col[-i] for i in hidden]
    h = len(frame(col.values()))
    words = [x for x in range(1 << n) if holds(rows, x)]
    x, st = read(n, rows)
    if x is not None:
        assert x in words
    if len(words) > 1:
        return "multiple"
    for choice in product(*(opts for _, opts in groups)):
        ext = [a for c in choice for a in c]
        if h < len(hidden):
            break
        for extra in combinations([col[a] for a in ext], h-len(hidden)):
            counts = sum(len(frame([col[v] for v in cols]+list(extra))) == h
                         for cols in product(*((i, -i) for i in hidden)))
            assert counts == int(len(frame(un+list(extra))) == h)
    if not words:
        return "no"
    y = words[0]
    chosen = [col[i if (y >> (i-1)) & 1 else -i] for i in range(1, n+1)]
    full = len(frame(chosen)) == h
    assert (x == y) == full and not st["cutoff"]
    return "spanned" if full else "deficient"


def small():
    rng = Random(7878)
    hist = Counter()
    for i in range(128):
        n = 7
        tested = [(1, 2, 3)] + ([(4, 5, 6)] if i % 3 else [])
        clauses = []
        for group in tested:
            for j in rng.sample(range(8), rng.randrange(4, 8)):
                clauses.append(tuple(-v if j >> d & 1 else v for d, v in enumerate(group)))
        rest = [t for t in combinations(range(1, n+1), 3) if t not in tested]
        for g in rng.sample(rest, rng.randrange(1, len(rest)+1)):
            clauses.append(tuple(v*rng.choice([-1, 1]) for v in g))
        hist[direct(n, clauses)] += 1
    print("random small", sorted(hist.items()))


def run():
    small()
    for lanes in [1, 2, 3, 4]:
        n, rows, _, k, good = check(lanes, 6, 114, True)
        alt = [i for j in [0, 1] for i in range(6*lanes) if (i//lanes) % 2 == j]
        w, st = read(n, rows, order=alt+[6*lanes])
        assert (w is None) == (lanes > 2)
        print(lanes, n, len(rows), "surplus", k, "max", good["peak"],
              "alternate", st["width"], st["peak"], st["cutoff"])
    n, rows, _, k, st = check(7, 3, 181)
    print("wide", n, len(rows), "surplus", k, st)
    for seed in [143, 914]:
        n, rows, x, k, st = check(2, 4, seed, True)
        print("reader", n, len(rows), "surplus", k, st, flush=True)
        signed(n, rows, x, seed+2026)


if __name__ == "__main__":
    run()
