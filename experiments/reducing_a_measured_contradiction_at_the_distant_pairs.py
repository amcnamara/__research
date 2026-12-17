"""Old search by binary contradictions, using only the signed rows.

The generator computes its word separately on the long controls.  Access to
the layout is needed only after search, for the signed address comparison.
"""

from collections import Counter
from itertools import product
from random import Random

from choosing_several_right_sides_at_the_genuine_address import old, signed
from reading_the_genuine_word_by_signed_clause_rank import (
    holds, inspect, label, span, support, total,
)
from which_triangle_patterns_survive_at_the_genuine_address import force


def impose(piv, v, c):
    while v:
        j = v.bit_length()-1
        if j not in piv:
            piv[j] = v, c
            return 0
        d, e = piv[j]
        v ^= d
        c ^= e
    return c


def lift(piv, rhs):
    z = 0
    for j in sorted(piv):
        v, c = piv[j]
        if ((c & rhs).bit_count() ^ (v & z).bit_count()) & 1:
            z |= 1 << j
    return z


def generate(basis):
    for flag in range(1 << len(basis)):
        yield total(basis[j] for j in support(flag))


def contradiction(n, neutral, anchors, false, limit):
    """false[i] is the signed false literal at a guessed site i."""
    piv = neutral.copy()
    all_sites = (2 << n)-2
    rhs = all_sites ^ sum(1 << j for j in anchors)
    unknown = all_sites ^ sum(1 << j for j in false)
    deps = []
    for i in range(1, n+1):
        row = label(false[i]) if i in false else label(i) | label(-i)
        c = impose(piv, row, 1 << i)
        if c:
            deps.append(c)
    if len(deps) > limit:
        return None
    if not any((c & rhs).bit_count() & 1 for c in deps):
        z = lift(piv, rhs)
        x = sum((j < 0) << (i-1) for i, j in false.items())
        for i in support(unknown):
            assert sum(bool(z & label(v)) for v in (i, -i)) == 1
            if z & label(-i):
                x |= 1 << (i-1)
        return x
    short = min(((c & unknown).bit_count(), c) for c in generate(deps)
                if (c & rhs).bit_count() & 1)[1]
    return short & unknown, total(label(false[i]) for i in support(short & ~unknown))


def extend(false, names):
    out = false.copy()
    for j in names:
        if out.setdefault(abs(j), j) != j:
            return None
    return out


def consistent(rows, false):
    return all(any(false.get(abs(t)) != t for t in c) for c in rows)


def units(rows, false):
    now = false.copy()
    while True:
        known = len(now)
        for c in rows:
            live = [v for v in c if now.get(abs(v)) != v]
            if not live:
                return None
            if len(live) == 1:
                now[abs(live[0])] = -live[0]
        if known == len(now):
            return now


def options(inc, pairs, false):
    # Prefer a single feasible option on the current partial word.
    best = None
    for i in support(pairs):
        moves = []
        for c in inc[i]:
            pick = tuple((-a if abs(a) == i else a) for a in c)
            if any(false.get(abs(a), a) != a for a in pick):
                continue
            if all(abs(a) in false for a in pick):
                # Already a sole hit. Any such row works in the proof.
                return i, [pick]
            moves.append(pick)
        if not moves:
            return i, []
        key = (len(moves), i not in false, i)
        if best is None or key < best[0]:
            best = key, moves
    return best[0][2], best[1]


def reductions(inc, rows, pairs, signed_start, false, stats, budget, forks, limit):
    if not pairs:
        yield signed_start, false, forks
        return
    expanded = units(rows, false)
    if expanded is None:
        return
    i, moves = options(inc, pairs, expanded)
    count = forks + int(len(moves) > 1)
    if count > limit:
        return
    for pick in moves:
        stats["hit trials"] += 1
        if stats["hit trials"] > budget:
            raise TimeoutError
        larger = extend(expanded, pick)
        assert larger is not None
        delta = total(label(j) for j in pick)
        yield from reductions(inc, rows, pairs ^ (1 << i), signed_start ^ delta,
                              larger, stats, budget, count, limit)


def read(n, rows, cap, budget=300000, forkcap=None):
    neutral = {}
    inc = {i: [] for i in range(1, n+1)}
    for row in rows:
        assert len({abs(i) for i in row}) == 3
        for i in row:
            inc[abs(i)].append(row)
        impose(neutral, total(label(a) for a in row), 0)
    k = len(neutral)-n
    stats = Counter()

    def visit(anchors, false, proofs, widths):
        if len(anchors) > 6*k or len(proofs) > k:
            return None
        near = {abs(v) for i in anchors for c in inc[i] for v in c}
        todo = sorted(near - set(false))
        for signs in product([-1, 1], repeat=len(todo)):
            stats["calls"] += 1
            if stats["calls"] > budget:
                raise TimeoutError
            now = extend(false, (i*s for i, s in zip(todo, signs, strict=True)))
            if not consistent(rows, now):
                continue
            result = contradiction(n, neutral, anchors, now, 7*k)
            if isinstance(result, int):
                if holds(rows, result):
                    return result, widths, proofs
                continue
            if result is None:
                continue
            pairs, start = result
            size = pairs.bit_count()
            stats["max pairs"] = max(size, stats["max pairs"])
            if size > cap or len(proofs) == k:
                continue
            for witness, larger, forks in reductions(inc, rows, pairs, start, now,
                                                       stats, budget, 0, n if forkcap is None else forkcap):
                used = {i for i, a in larger.items() if witness & label(a)}
                assert witness == total(label(larger[i]) for i in used)
                assert len(used-anchors) % 2 == 1
                assert len(span(proofs+[witness])) == 1+len(proofs)
                assert impose(neutral.copy(), witness, 1) == 1
                answer = visit(anchors | used, larger, proofs+[witness], widths+[(size, forks)])
                if answer is not None:
                    return answer
        return None

    try:
        found = visit(set(), {}, [], []) if k >= 0 else None
    except TimeoutError:
        stats["timed out"] += 1
        found = None
    return k, found, stats


def stretched(m):
    # The only satisfying word is zero. Positive first and negative last
    # are the two terminals in each implication chain.
    assert m >= 3
    rows = force(1, 2, 3)+[(-4, 1, 2), (-5, 1, 2)]
    offset = 5+2*(m-1)
    for t in range(1, m):
        for v in (4+2*t, 5+2*t):
            rows.append((-v, 2+2*t, 3+2*t))
    for s in range(3):
        for t in range(1, m):
            j = offset+s*m+t
            rows.append((-j, j+1, 4+2*t))
    first = [offset+1+s*m for s in range(3)]
    rows.extend(tuple(first[abs(i)-1] if i > 0 else -first[-i-1]-m+1
                      for i in row) for row in force(1, 2, 3))
    return offset+3*m, rows


def shuffle(n, rows, seed):
    rng = Random(seed)
    perm = list(range(1, n+1))
    rng.shuffle(perm)
    perm = [rng.choice([-1, 1])*i for i in perm]
    new = [tuple((1 if t > 0 else -1)*perm[abs(t)-1] for t in c) for c in rows]
    rng.shuffle(new)
    return new, sum(1 << (-i-1) for i in perm if i < 0)


def check_stretched(m, seed):
    n, rows = stretched(m)
    rows, expected = shuffle(n, rows, seed)
    k, hit, calls = read(n, rows, n, forkcap=2)
    assert k == 2 and max(Counter(a for c in rows for a in c).values()) <= 6
    x, path, proofs = hit
    assert x == expected and holds(rows, x)
    assert [t for t, _ in path] == [1, 2*m-1]
    assert len(proofs) == 2 and inspect(n, rows, x) == (2, 6, 6)
    assert read(n, rows, 2*m-2)[1] is None
    return n, rows, x, path, calls


def small():
    counts = Counter()
    rng = Random(303314)
    for n in range(3, 9):
        for j in range(64):
            if n == 3:
                base = force(1, 2, 3)
            else:
                base = []
                for _ in range(8*n):
                    bits = rng.randrange(7)
                    sites = rng.sample(range(1, n+1), 3)
                    base.append(tuple(i if bits >> a & 1 else -i for a, i in enumerate(sites)))
                base = sorted(set(base))
            rows, test = shuffle(n, base, 100*j+n)
            if j % 2:
                rows.append(tuple((-i if test >> (i-1) & 1 else i) for i in (1, 2, 3)))
            legal = [x for x in range(1 << n) if holds(rows, x)]
            k, ans, stats = read(n, rows, n)
            assert not stats["timed out"]
            if ans is not None:
                assert ans[0] in legal and len(ans[1]) <= k
            if len(legal) == 1:
                assert ans and ans[0] == legal[0]
            counts[min(len(legal), 2)] += 1
    print("384 small old tests by count (two or more grouped)", sorted(counts.items()))


def run():
    small()
    for layers in (0, 3, 25):
        n, rows = old(layers)
        k, found, stats = read(n, rows, 1)
        assert k == 2 and found[0] is not None
        x, path, _ = found
        assert [t for t, _ in path] == [1, 0] and holds(rows, x)
        print("private overlaps", layers+1, n, "path", path, stats)
    hist = Counter()
    for m in [3, 4, 6, 12, 28, 50]:
        for seed in range(16):
            n, rows, x, path, stats = check_stretched(m, seed)
            hist[path[-1][1]] += 1
    print("96 shuffled chains, second-step forks", sorted(hist.items()))
    for seed in (21, 31):
        n, rows, x, path, stats = check_stretched(50, seed)
        print("stretched", n, len(rows), path, stats, flush=True)
        signed(n, rows, x, 7133+seed)


if __name__ == "__main__":
    run()
