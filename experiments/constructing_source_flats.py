"""Raw-loss controls for fair signed blocks, exact matching, and cyclic padding."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, exp
from random import Random

from dense_affine_conditioning import all_flats, full
from hamming_ball_masks import square_walk


def raw(word, rows):
    return sum(w for row, w in rows
               if all(bool(word >> (abs(l)-1) & 1) != (l > 0) for l in row))


def couplings(rows):
    edges = Counter()
    for row, w in rows:
        for a, b in combinations(row, 2):
            key = tuple(sorted((abs(a)-1, abs(b)-1)))
            edges[key] += w if (a > 0) == (b > 0) else -w
    return edges


def optimum_pairing(n, edges):
    # Finite exact control for the weighted-blossom step in the theorem.
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0, ()
        first = (mask & -mask).bit_length()-1
        rest = mask ^ (1 << first)
        best = solve(rest)
        for other in range(first+1, n):
            w = edges[first, other]
            if (rest >> other & 1) and w:
                value, pairing = solve(rest ^ (1 << other))
                if value+abs(w) > best[0]:
                    best = value+abs(w), ((first, other, int(w > 0)),)+pairing
        return best
    return solve((1 << n)-1)


def chart_map(n, pairing):
    direction = list(range(n))
    offset = 0
    for first, other, diff in pairing:
        direction[other] = first
        offset |= diff << other
    return direction, offset


def conditional_mean(rows, direction, offset, fixed=0, values=0):
    cost = Fraction()
    for row, w in rows:
        atom, possible = {}, True
        for l in row:
            i = abs(l)-1
            switch = direction[i]
            v = int(l < 0) ^ (offset >> i & 1)
            if switch in atom and atom[switch] != v:
                possible = False
            atom[switch] = v
            if fixed >> switch & 1 and (values >> switch & 1) != v:
                possible = False
        if possible:
            cost += Fraction(w, 1 << sum(not (fixed >> s & 1) for s in atom))
    return cost


def construct(rows, direction, offset):
    fixed = values = 0
    bound = conditional_mean(rows, direction, offset)
    for s in sorted(set(direction)):
        bit = 1 << s
        fixed |= bit
        if conditional_mean(rows, direction, offset, fixed, values | bit) < conditional_mean(
                rows, direction, offset, fixed, values):
            values |= bit
    x = offset ^ sum((values >> s & 1) << i for i, s in enumerate(direction))
    assert raw(x, rows) == conditional_mean(rows, direction, offset, fixed, values) <= bound
    return x


def partitions(items, maxsize):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for extra in range(min(maxsize-1, len(rest))+1):
        for chosen in combinations(rest, extra):
            for suffix in partitions(tuple(i for i in rest if i not in chosen), maxsize):
                yield ((first,)+chosen,)+suffix


def pairing_controls():
    rng = Random(649172)
    charts = 0
    n = 5
    for _ in range(12):
        rows = [(tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), 3)), rng.randint(1,5))
                for _ in range(13)]
        edges = couplings(rows)
        w = sum(c for _, c in rows)
        maximum, match = optimum_pairing(n, edges)
        best = None
        losses = [raw(x, rows) for x in range(1 << n)]
        for part in partitions(tuple(range(n)), 2):
            pairs = [p for p in part if len(p) == 2]
            for flips in product((0, 1), repeat=len(pairs)):
                chart = [(i, j, b) for (i, j), b in zip(pairs, flips)]
                pts = [x for x in range(1 << n) if all(((x >> i ^ x >> j) & 1) == b for i,j,b in chart)]
                direct = Fraction(sum(losses[x] for x in pts), len(pts))
                formula = Fraction(w+sum(edges[i,j]*(-1)**b for i,j,b in chart), 8)
                assert direct == formula == conditional_mean(rows, *chart_map(n, chart))
                best = direct if best is None else min(best, direct)
                charts += 1
        assert best == Fraction(w-maximum, 8)
        assert raw(construct(rows, *chart_map(n, match)), rows) <= best
    return charts


def torus(side):
    rng = Random(329)
    rows = []
    for v in range(side**2):
        i, j = v % side, v//side
        for a, b in ((1,0), (-1,0), (0,1), (0,-1)):
            other = (i+a)%side + side*((j+b)%side)
            sign = rng.choice((-1, 1))
            third = -(2*other+1) if v == 0 and other == 1 else 2*other+1
            rows.append(((sign*(2*v+1), sign*(2*v+2), third), 1))
    assert len({frozenset(map(abs, row)) for row,_ in rows}) == len(rows)
    corners = [row for row,_ in rows if abs(row[0]) in (1, 2*(side+1)+1)
               and abs(row[2]) in (3, 2*side+1)]
    assert len(corners) == 4
    assert all(k % 2 == 0 for k in Counter(abs(l) for row in corners for l in row).values())
    assert sum(l < 0 for row in corners for l in row) % 2 == 1
    edges = couplings(rows)
    used, chart = set(), []
    for pair, val in sorted(edges.items(), key=lambda item: -abs(item[1])):
        if used.isdisjoint(pair):
            chart.append((*pair, int(val > 0)))
            used.update(pair)
    # This greedy certificate reaches the global upper bound on this family.
    assert sum(abs(edges[i,j]) for i,j,b in chart) == len(rows)
    dirs, offset = chart_map(2*side**2, chart)
    assert conditional_mean(rows, dirs, offset) == 0 and raw(construct(rows, dirs, offset), rows) == 0
    return len(rows), len(set(dirs))


def pad(source, n):
    result = []
    for k, (row, w) in enumerate(source):
        a,b,c = row
        p = n+k+1
        result += [(out, w) for out in ((a,b,c), (a,-b,p), (b,-c,p), (c,-a,p))]
    return result


def padding_controls():
    checks = 0
    for signs in product((-1, 1), repeat=3):
        old = [(tuple(l*i for i,l in enumerate(signs, 1)), 1)]
        rows = pad(old, 3)
        for x in range(16):
            v = raw(x, rows)
            assert v in (0, 1) and v+raw(15 ^ x, rows) == 1
            assert raw(x | 8, rows) == raw(x, old) <= v
            checks += 1
        assert not any(couplings(rows).values())
    old = [((1,2,3),1), ((-1,2,4),1), ((-2,-3,4),1), ((1,-3,-4),1)]
    rows = pad(old, 4)
    assert not any(couplings(rows).values())
    for x in range(16):
        assert min(raw(x | p << 4, rows) for p in range(16)) == raw(x, old)
    for x in range(256):
        assert raw(x, rows)+raw(x ^ 255, rows) == 4
    losses = [raw(x, rows) for x in range(256)]
    rng = Random(911)
    for rank in (1, 2, 3):
        for trial in range(20):
            chart = full(8)
            while len(chart.directions) > 8-rank:
                nxt = chart.pin(rng.randrange(1, 256), rng.randrange(2))
                if nxt is not None:
                    chart = nxt
            pts = chart.points()
            assert 2*sum(losses[x] for x in pts) >= len(pts)*(4-3*rank)
    # An exact probability test with L=1, Delta=1: disjoint blocks under all
    # uniform site switches have independent fair Boolean costs.
    m, gamma = 16, Fraction(1,8)
    p = Fraction(sum(comb(m,j) for j in range(int(gamma*m)+1)), 2**m)
    bound = exp(-float((Fraction(1,2)-gamma)**2*m/2))
    assert p <= bound
    # On eight sites impose two dense parities on latent independent pairs.
    group = [(0,4,1), (1,5,0), (2,6,1), (3,7,1)]
    def generate(s):
        return s | sum(((s >> a & 1) ^ v) << b for a,b,v in group)
    pts = [generate(s) for s in range(16)]
    assert sum(raw(x, rows) for x in pts) == 2*len(pts)
    good = {s for s in range(16) if raw(pts[s], rows) <= 1}
    for u,v in product((0,1), repeat=2):
        sub = {s for s in range(16) if (s & 7).bit_count() % 2 == u and (s & 13).bit_count() % 2 == v}
        assert len(sub) == 4 and Fraction(len(sub & good),len(sub)) <= 4*Fraction(len(good),16)
    return checks


def chart_optimizer_control():
    # Real proper clauses testing two heavy parity forms and one lighter one.
    n = 4
    rows = []
    for mask, weight in ((9, 5), (6, 8), (4, 1)):
        support = [i for i in range(n) if mask >> i & 1]
        scope = (support + [i for i in range(n) if i not in support])[:3]
        for corner in product((0, 1), repeat=3):
            word = sum(v << i for i,v in zip(scope, corner))
            if (word & mask).bit_count() % 2:
                rows.append((tuple((-1 if v else 1)*(i+1) for i,v in zip(scope,corner)), weight))
    rows += [(tuple(s*i for i,s in enumerate(signs, 1)), 1)
             for signs in product((-1,1), repeat=3)]
    W = sum(w for _,w in rows)
    costs = [raw(x, rows) for x in range(1 << n)]
    coeff = {a: Fraction(sum(v*(-1)**((a&x).bit_count()) for x,v in enumerate(costs)), 1 << n)
             for a in range(1 << n)}
    active = {a for a in coeff if a and coeff[a]}
    assert active == {4,6,9}
    C = sum(abs(coeff[a]) for a in active)
    all_affine = all_flats(n)
    spaces = [f for f in all_affine if 0 in f]
    opt = min(Fraction(sum(costs[x] for x in f), len(f)) for f in all_affine if len(f) >= 4)
    assert opt == Fraction(3,2)

    # Enumerate an actual short Margulis walk on 16 weighted slots. On this
    # control two neighboring samples already suffice for the exact optimum.
    size = 16
    counts = {a: size*abs(coeff[a])/C for a in active}
    slots = {a: int(c) for a,c in counts.items()}
    rem = size-sum(slots.values())
    for a in sorted(active, key=lambda a: counts[a]-slots[a], reverse=True)[:rem]:
        slots[a] += 1
    labels = [a for a,count in slots.items() for _ in range(count)]
    walk = square_walk(4)
    seen = set()
    for start, row in enumerate(walk):
        for end, multiplicity in enumerate(row):
            if not multiplicity:
                continue
            for options in product((None, 0, 1), repeat=2):
                chart = full(n)
                for a,v in zip((labels[start], labels[end]), options):
                    if v is not None:
                        chart = chart.pin(a, v)
                        if chart is None:
                            break
                if chart:
                    pts = chart.points()
                    seen.add(pts)
                    predicted = sum(c*(-1)**((chart.offset&a).bit_count()) for a,c in coeff.items()
                                    if all((v&a).bit_count() % 2 == 0 for v in chart.directions))
                    assert predicted == Fraction(sum(costs[x] for x in pts),len(pts))
    assert min(Fraction(sum(costs[x] for x in f),len(f)) for f in seen) == opt
    hit_checks = 0
    for u in spaces:
        spectrum = sorted(active & u)
        for signs in product((0, 1), repeat=len(spectrum)):
            sample = {a for a,b in zip(spectrum,signs) if b}
            span = {0}
            for a in sample:
                span |= {y^a for y in span}
            omitted = sum(abs(coeff[a]) for a in (active & u)-span)
            for slack in (Fraction(1,64), Fraction(1,16), Fraction(1,8)):
                heavy = [k for k in spaces if k < u and len(k)*2 == len(u)
                         and sum(abs(coeff[a]) for a in (active & u)-k) >= slack*W/2]
                if all(sample-k for k in heavy):
                    assert omitted < slack*W
                    hit_checks += 1
    return len(seen), hit_checks, opt


def triangle_controls():
    verts = tuple(range(6))
    for missing in (False, True):
        edges = {(0,1), (1,2), (0,2), (3,4), (4,5), (3,5), (2,3)}
        if missing:
            edges.remove((3,5))
        rows = []
        for e, (u,v) in enumerate(sorted(edges)):
            a,b,p = u+1, v+1, len(verts)+e+1
            rows += [(row, 1) for row in ((a,-b,p), (a,-b,-p), (-a,b,p), (-a,b,-p))]
        for x in range(1 << len(verts)):
            cost = sum((x>>u ^ x>>v) & 1 for u,v in edges)
            assert cost == raw(x, rows) == raw(x | (((1 << len(edges))-1) << len(verts)), rows)
        best = max(sum(any(u in g and v in g for g in part) for u,v in edges)
                   for part in partitions(verts, 3))
        assert (best == 6) == (not missing)


if __name__ == "__main__":
    print(f"Compared {pairing_controls()} signed matchings to raw enumeration and conditional words.")
    for side in (4, 8):
        rows, dim = torus(side)
        print(f"{side}x{side} torus: {rows} distinct-scope clauses, passing flat of dimension {dim}.")
    charts, identities, opt = chart_optimizer_control()
    print(f"Weighted walk found the best rank-two mean {opt} over {charts} candidate charts; "
          f"{identities} subspace hitting checks passed.")
    n = padding_controls()
    triangle_controls()
    print(f"{n} signed padding evaluations, a 256-word shared image, dense pins, and triangle partition passed.")
