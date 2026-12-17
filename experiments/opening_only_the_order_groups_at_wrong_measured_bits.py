"""Read the hidden sign diagonal, opening groups only at failed clauses.

The reader uses the signed old rows, bag size and attempt cap. For the
control, make a long order with independent local reversals. The true
orientation of a whole chain can lose to its opposite on completion rank.
"""

from collections import Counter
from itertools import product
from random import Random

from choosing_several_right_sides_at_the_genuine_address import signed
from reading_the_genuine_word_by_signed_clause_rank import (
    early, holds, inspect, linear, span, support, total,
)
from which_triangle_patterns_survive_at_the_genuine_address import force


def mask(indices):
    return sum(1 << j for j in indices)


def echelon(pairs, lowest=False):
    piv = {}
    for v, w in pairs:
        while v:
            j = ((v & -v) if lowest else v).bit_length()-1
            if j not in piv:
                piv[j] = v, w
                break
            d, e = piv[j]
            v ^= d
            w ^= e
    return piv


def combine(piv, v):
    w = 0
    while v:
        j = v.bit_length()-1
        if j not in piv:
            return None
        d, e = piv[j]
        v ^= d
        w ^= e
    return w


def public(n, rows):
    """H=G Cpos where R G R=R. R is the unsigned occurrence matrix."""
    r = [mask(abs(i)-1 for i in c) for c in rows]
    pos = [mask(i-1 for i in c if i > 0) for c in rows]
    piv = echelon(((v, 1 << j) for j, v in enumerate(r)), lowest=True)
    g = [0]*n
    for i in sorted(piv, reverse=True):
        v, w = piv[i]
        g[i] = w ^ linear(g, v ^ (1 << i))
    gr = [linear(r, w) for w in g]
    assert [linear(gr, v) for v in r] == r
    return [linear(pos, w) for w in g], n-len(piv)


def diagonal(h, block):
    return sum(h[i] & (1 << i) for i in support(block))


def predict(h, before, block, after):
    """Unopened group. All row choices use visible entries."""
    piv = echelon((h[i] & before, h[i]) for i in support(after))
    ans = 0
    for i in support(block):
        d = combine(piv, h[i] & before)
        ans |= (h[i] ^ (d or 0)) & (1 << i)
    return ans


def sections(h, before, after, groups):
    earlier = before
    later = after | total(groups)
    for g in groups:
        later ^= g
        yield earlier, g, later, predict(h, earlier, g, later)
        earlier |= g


def first_bad(rows, y):
    return next((c for c in rows if not any(early.bit(y, v) for v in c)), None)


def solve(n, rows, width, cap):
    h, _ = public(n, rows)
    stats = Counter()

    def visit(leaves, y, budget):
        stats["nodes"] += 1
        failed = first_bad(rows, y)
        if failed is None:
            assert holds(rows, y)
            return y, cap-budget
        if not budget:
            return None
        for j, (p, g, f, old, level) in enumerate(leaves):
            if not any(g >> (abs(i)-1) & 1 for i in failed):
                continue
            if g.bit_count() == 1:
                # A corrected singleton is frozen.
                moves = [([], old ^ g)]
            else:
                sites = list(support(g))
                if level == 0:
                    orders = [[mask(sites[i:i+width]) for i in range(0, n, width)]]
                else:
                    units = [1 << i for i in sites]
                    orders = [units, units[::-1]]
                moves = []
                for order in orders:
                    opened = [u+(level+1,) for u in sections(h, p, f, order)]
                    moves.append((opened, total(z[3] for z in opened)))
            for opened, new in moves:
                stats[level] += 1
                sub = leaves[:j]+opened+leaves[j+1:]
                found = visit(sub, y ^ old ^ new, budget-1)
                if found is not None:
                    return found
        return None

    all_bits = (1 << n)-1
    start = diagonal(h, all_bits)
    return visit([(0, all_bits, 0, start, 0)], start, cap), stats


def min_completion(rows, word, order):
    """Lower triangle including the diagonal in the given order."""
    suffix = 0
    prefix = mask(order)
    piv = {}
    for i in reversed(order):
        want = (rows[i] ^ (word & (1 << i))) & prefix
        representation = combine(piv, want)
        if representation is None:
            suffix += 1
        prefix ^= 1 << i
        piv = echelon((u & prefix, 0) for u in
                      [want]+[r for r, _ in piv.values()])
    return suffix


def check_completion():
    # All four-by-four lower triangles and every fill of the six holes.
    hist = Counter()
    for raw in range(1024):
        data = [(raw >> (i*(i+1)//2)) & ((2 << i)-1) for i in range(4)]
        r = min_completion(data, 0, list(range(4)))
        assert min(len(span(x | (y << (i+1)) for i, (x, y) in enumerate(zip(data, choice))))
                   for choice in product(range(8), range(4), range(2), range(1))) == r
        hist[r] += 1
    print("triangular minima", sorted(hist.items()))


def independent(vectors):
    pivots = {}
    kept = []
    for v, i in vectors:
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v
                kept.append(i)
                break
            v ^= pivots[j]
    return kept


def check_groups():
    rng = Random(720)
    touched = 0
    for n in [7, 11, 19, 34]:
        whole = (1 << n)-1
        for k in range(6):
            for trial in range(32):
                a = [rng.getrandbits(k) for _ in range(n)]
                b = [rng.getrandbits(n) for _ in range(k)]
                noise = [linear(b, v) for v in a]
                x = rng.getrandbits(n)
                order = list(range(n))
                rng.shuffle(order)
                h = noise.copy()
                later = whole
                for i in order:
                    later ^= 1 << i
                    h[i] ^= (x & (1 << i)) | (rng.getrandbits(n) & later)
                rows = independent((noise[i], i) for i in reversed(order))
                cols = independent((sum((noise[j] >> i & 1) << j for j in range(n)), i)
                               for i in order)
                pivots = set(rows+cols)
                assert len(pivots) <= 2*k
                assert min_completion(h, x, order) <= len(rows)
                for width in [1, 2, n//2, n]:
                    groups = [mask(order[i:i+width]) for i in range(0, n, width)]
                    for _, block, _, pred in sections(h, 0, 0, groups):
                        if pred != x & block:
                            assert pivots.intersection(support(block))
                            touched += 1
    print("768 diagrams, erroneous groups with pivots", touched)


def chain(width, count, seed):
    """Only the generator uses the order and planted signs."""
    size = width*count
    assert size % 2
    rng = Random(seed)
    truth = rng.getrandbits(size)
    order = []
    for start in range(0, size, width):
        group = list(range(start, start+width))
        if rng.getrandbits(1):
            group.reverse()
        order.extend(group)
    live = [(1 if truth >> i & 1 else -1)*(i+1) for i in order]
    a, b, c = size+1, size+2, size+3
    pins = force(a, b, c)
    negative = (-a, -b, -c)
    pins.remove(negative)
    rows = [negative, (-live[0], -a, -b)]
    rows.extend((i, -j, a) for i, j in zip(live, live[1:]))
    rows.append((live[-1], a, b))
    rows.extend(pins)
    return size+3, rows, order, truth


def example(width, count, seed):
    n, rows, order, x = chain(width, count, seed)
    arr = order+list(range(n-3, n))
    rev = order[::-1]+list(range(n-3, n))
    h, loss = public(n, rows)
    wrong = diagonal(h, (1 << n)-1)
    assert x ^ wrong == (1 << (n-3))-1
    assert min_completion(h, wrong, rev) == 0
    assert min_completion(h, x, arr) == 1
    assert min_completion(h, x, rev) == n-3
    assert first_bad(rows, wrong) is not None
    assert holds(rows, x)
    seen = []
    for take in [1, width]:
        groups = [mask(range(i, min(i+take, n))) for i in range(0, n, take)]
        pred = total(p for _, _, _, p in sections(h, 0, 0, groups))
        seen.append((x ^ pred).bit_count())
    answer, stats = solve(n, rows, width, 6)
    recovered, steps = answer
    assert recovered == x and steps <= 6
    k, s, _ = inspect(n, rows, x)
    print("bags", count, "width", width, "rank surplus", k, "residual support", s,
          "unsigned loss", loss, "mistakes", (x ^ wrong).bit_count(), seen,
          "steps", steps, "nodes", stats["nodes"], flush=True)
    return n, rows, recovered


if __name__ == "__main__":
    check_completion()
    check_groups()
    example(5, 27, 1710)
    n, clauses, word = example(9, 7, 1713)
    signed(n, clauses, word, 4126)
