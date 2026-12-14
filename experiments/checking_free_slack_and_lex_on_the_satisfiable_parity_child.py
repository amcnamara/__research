"""Interleave free bits with a satisfiable parity child and charge new rows.

No parent elimination routines are used. Polynomials are evaluated on a ball
and multiplied pointwise only when their squarefree degree is below the cap.
The intersection with lower degree is recomputed by a separate linear solve.
"""

from argparse import ArgumentParser
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from random import Random


def points(n, d):
    return [sum(1 << i for i in inds) for k in range(d + 1) for inds in combinations(range(n), k)]


def insert(space, v):
    while v:
        p = (v & -v).bit_length() - 1
        if p not in space:
            space[p] = v
            return True
        v ^= space[p]
    return False


def basis(rows):
    out = {}
    for v in rows:
        insert(out, v)
    return out


def includes(space, v):
    return not insert(space.copy(), v)


def low_part(space, small, width):
    # Attach the represented vector to an independent coordinate block.
    # The constraints are on the first half only.
    together = basis([*space.values(), *(v | (v << width) for v in small)])
    return [v >> width for i, v in together.items() if i >= width]


def product(one, pieces):
    for v in pieces:
        one &= v
    return one


@cache
def presented(n, slack, seed):
    # Negative keys use the signed core of the original receiver. Give each
    # of the added free sites a public position and shear later names by it.
    from choosing_a_parity_branch_on_mixed_pigeonhole_guards import fixture

    m, _, H, rows, mark, keys, L = fixture(4, 0, -1 - seed)
    assert m == n and len(rows) == 10193 and abs(keys[0]) == mark == 2055
    F = [1, 9, 17][:slack]
    P = [i for i in range(m + slack) if i not in F]
    S = [
        (1 << i) | sum(1 << z for z in F if z < i) | ((a < 0) << (m + slack))
        for i, a in zip(P, keys, strict=True)
    ]
    x = [linear(v >> 1, S, 0) ^ ((v & 1) << (m + slack)) for v in L]
    return x + [1 << f for f in F], S, H


def mix(n, slack, seed):
    if seed < 0:
        return presented(n, slack, seed)[0]
    wires = [1 << i for i in range(n + slack)]
    if seed:
        rng = Random(seed)
        rng.shuffle(wires)
        for _ in range(8 * len(wires)):
            i, j = rng.sample(range(len(wires)), 2)
            wires[i] ^= wires[j]
        wires = [v | (rng.randrange(2) << len(wires)) for v in wires]
    return wires


def linear(mask, wires, one):
    s = 0
    for i, v in enumerate([*wires, one]):
        if mask >> i & 1:
            s ^= v
    return s


def constraints(k, variables, one):
    p = iter(variables)
    holes = [[next(p) for _ in range(k + 1)] for j in range(k)]
    pin = next(p)
    rows = []
    parities = [one] * k + [pin]
    for block in holes:
        q = 0
        for i in reversed(range(k + 1)):
            if i < k:
                rows.append((block[i] & q, 2))
            q ^= block[i]
            parities[i] ^= block[i]
    return rows + [(x, 1) for x in [*parities, pin]], holes[0][-1]


def calculate(k, slack, seed, cap):
    n = k * (k + 1) + 1
    chart = mix(n, slack, seed)
    w = len(chart)
    pts = points(w, cap)
    size = len(pts)
    one = (1 << size) - 1
    xs = [sum(((v >> i) & 1) << t for t, v in enumerate(pts)) for i in range(w)]
    chartvals = [linear(row, xs, one) for row in chart]
    rows, target = constraints(k, chartvals, one)
    levels = [[product(one, sub) for sub in combinations(xs, i)] for i in range(cap)]
    mul = [[x for group in levels[: r + 1] for x in group] for r in range(cap)]
    small = mul[-1]
    # Single pass uses formal input degrees before Boolean reduction.
    space = basis(f & g for f, deg in rows for g in mul[cap - deg])
    target2 = product(target, chartvals[n:])
    log = []
    while True:
        log.append(
            (
                len(space),
                includes(space, target),
                includes(space, target2) if cap >= slack + 1 else None,
            )
        )
        low = low_part(space, small, size)
        for v in low:
            for x in xs:
                insert(space, v & x)
        if len(space) == log[-1][0]:
            break
    # Dimensions of successively filtered pieces using all ambient variables.
    dims = [len(low_part(space, ml, size)) for ml in mul] + [len(space)]
    return log, dims


def scan(k):
    for cap in [2, 3]:
        active, score = calculate(k, 0, 0, cap)
        for s in range(1, 4):
            for seed in [0, 3847, 5290]:
                extended, lows = calculate(k, s, seed, cap)
                assert lows == [
                    sum(comb(s, r) * score[t - r] for r in range(min(s, t) + 1))
                    for t in range(cap + 1)
                ]
                assert active[-1][1] == extended[-1][1]
                if cap >= s + 1:
                    assert extended[-1][2] == active[-1][1]
                if s == 2 and seed == 3847:
                    print("cap", k, cap, "active", score, "mixed", lows, extended)


def solve_by_evaluation(k):
    # List directly on both small unexpanded cores.
    n = k * (k + 1) + 1
    out = []
    for x in range(1 << n):
        rows, target = constraints(k, [(x >> i) & 1 for i in range(n)], 1)
        if all(v == 0 for v, _ in rows):
            assert not target
            out.append(x)
    assert sorted(out) == sorted(permutation_words(k))
    return out


def permutation_words(k):
    return [sum(1 << (j * (k + 1) + v) for j, v in enumerate(p)) for p in permutations(range(k))]


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def split(chart, n):
    w = len(chart)
    # Each old active name is an affine form, with constant in slot w.
    rows = [(v % (1 << w), 1 << i) for i, v in enumerate(chart[:n])]
    offset = sum((v >> w) << i for i, v in enumerate(chart[:n]))
    pivots = {}
    for _ in range(n):
        row, T = max(rows)
        rows.remove((row, T))
        p = row.bit_length() - 1
        assert p >= 0

        def reduce_one(x, y, row=row, T=T, p=p):
            return (x ^ row, y ^ T) if (x >> p) & 1 else (x, y)

        rows = [reduce_one(x, y) for x, y in rows]
        pivots = {q: reduce_one(x, y) for q, (x, y) in pivots.items()}
        pivots[p] = (row, T)
    free = [i for i in range(w) if i not in pivots]
    P = sorted(pivots)
    forms = [pivots[i][0] for i in P]
    T = [pivots[i][1] for i in P]
    assert all(
        v >> p == 1 and set(indices(v ^ (1 << p))) <= set(free)
        for p, v in zip(P, forms, strict=True)
    )
    return P, free, forms, T, offset


def act(forms, x):
    return sum(((v & x).bit_count() & 1) << i for i, v in enumerate(forms))


def gb(w, sol, kind):
    # Enumerate monomials in ascending order. The integer bit set is their
    # squarefree support. A negative singleton records a formal square.
    def order(m):
        if kind == "grevlex":
            return m.bit_count(), -int(f"{m:0{w}b}"[::-1], 2)
        return (0 if kind == "lex" else m.bit_count()), m

    vectors = [sum(((x >> i) & 1) << j for j, x in enumerate(sol)) for i in range(w)]
    lookup = {}
    free = []
    queue = [(order(0), 0)]
    seen = {0}
    leading = {}
    while queue:
        _, m = heappop(queue)
        if any((m & t) == t for t in leading):
            continue
        v = product((1 << len(sol)) - 1, (vectors[i] for i in indices(m)))
        relation = {m}
        while v:
            j = v.bit_length() - 1
            if j not in lookup:
                lookup[j] = (v, relation)
                free.append(m)
                for b in range(w):
                    z = m | 1 << b
                    if z not in seen:
                        seen.add(z)
                        heappush(queue, (order(z), z))
                break
            pivot, dep = lookup[j]
            relation ^= dep
            v ^= pivot
        if not v:
            leading[m] = relation
    assert len(free) == len(sol)
    for j in range(w):
        if (1 << j) in free:
            leading[-(1 << j)] = {-(1 << j), 1 << j}
    return set(free), leading


def lift_poly(terms, forms):
    def single(m):
        if m < 0:
            image = forms[(-m).bit_length() - 1]
            p = 1 << (image.bit_length() - 1)
            return {-p} | {1 << i for i in indices(p ^ image)}
        e = {0}
        for i in indices(m):
            nxt = set()
            for x in e:
                for j in indices(forms[i]):
                    nxt ^= {x | 1 << j}
            e = nxt
        return e

    out = set()
    for m in terms:
        out ^= single(m)
    return out


def pivot_image(P, m):
    return (-1 if m < 0 else 1) * sum(1 << P[i] for i in indices(abs(m)))


def degree(m):
    return 2 if m < 0 else m.bit_count()


def ideals(k, s, seed, solutions):
    n = k * (k + 1) + 1
    chart = mix(n, s, seed)
    P, F, Y, T, offset = split(chart, n)
    xs = [act(T, x ^ offset) for x in solutions]
    tail = [pivot_image(F, z) for z in range(1 << s)]
    mixed = [z ^ pivot_image(P, x ^ act(Y, z)) for x in xs for z in tail]
    assert {act(chart[:n], a | 1 << (n + s)) for a in mixed} == set(solutions)
    assert len(mixed) == len(set(mixed))
    counts = []
    for order in ("grlex", "grevlex", "lex"):
        std, active = gb(n, xs, order)
        visible, actual = gb(n + s, mixed, order)
        assert {pivot_image(P, x) | z for x in std for z in tail} == visible
        expanded = {pivot_image(P, m): lift_poly(f, Y) for m, f in active.items()}
        for i in F:
            expanded[-(1 << i)] = {-(1 << i), 1 << i}
        assert expanded == actual
        assert all(
            max(map(degree, f)) == max(map(degree, expanded[pivot_image(P, m)]))
            for m, f in active.items()
        )
        fallen = sum(max(map(degree, f)) > degree(m) for m, f in actual.items())
        assert order == "lex" or not fallen
        counts.append((len(actual), max(degree(x) for f in actual.values() for x in f), fallen))
    return F, counts


def two_positions(k, second):
    # A test chart substitution. A variable in the restricted equation is
    # represented by the set containing its singleton, a polynomial by
    # the set of its squarefree terms.
    h = k - 2
    L = [j for j in range(1, k) if j != second]

    def entry(i, j):
        return 1 << (1 + i * h + L.index(j))

    allowed = [{L[(i + t) % h] for t in range(3)} for i in range(k)]
    x = {}
    fixed = {0, second}
    for i in range(k + 1):
        for j in range(k):
            x[i, j] = int(j in fixed) if i == k else entry(i, j) if j in allowed[i] else 0
    assert x[k, 0] == 1 and sum(x[k, j] for j in range(k)) == 2
    # A single forced position breaks the dummy parity.
    assert x[k, 0] ^ x[k, second] == 0 and x[k, 0] != 0
    pairs = set()
    for j in L:
        pairs.update(u | v for u, v in combinations([x[i, j] for i in range(k) if x[i, j]], 2))
    for j in range(k):
        for i in range(k):
            guard = {x[i, j] | x[t, j] for t in range(i + 1, k + 1) if x[i, j] and x[t, j]}
            assert guard <= pairs
    for i in range(k):
        a, b, c = sorted(x[i, j] for j in allowed[i])
        row = {0, a, b, c, a | b, a | c, b | c, a | b | c}
        forbidden = {a | b, a | c, b | c}
        assert row ^ forbidden ^ {(a | b) | c} == {0, a, b, c}
    return len(pairs)


def formal_mac(k, s, seed, cap, order):
    # A monomial is the sum of its variable names, with base-four digits
    # recording formal multiplicities through degree three. Lex order is
    # ordinary integer order on these codes.
    n = k * (k + 1) + 1
    w = n + s
    assert cap <= 3
    singles = [1 << (2 * i) for i in range(w)]
    levels = [[sum(c) for c in combinations_with_replacement(singles, i)] for i in range(cap + 1)]
    deg = {m: i for i, v in enumerate(levels) for m in v}
    mon = sorted(deg, key=lambda m: (deg[m] if order == "grlex" else 0, m), reverse=True)
    inv = {m: i for i, m in enumerate(mon)}

    def pack(row):
        v = 0
        for t in row:
            v ^= 1 << inv[t]
        return v

    def terms(v):
        return [mon[i] for i in indices(v)]

    def multiply(v, m):
        return pack(t + m for t in terms(v))

    def degree_row(row):
        return max(deg[t] for t in terms(row))

    def multiples(row):
        if row:
            for lev in levels[: cap - degree_row(row) + 1]:
                for m in lev:
                    yield multiply(row, m)

    chart = mix(n, s, seed)
    linear_rows = [pack((singles + [0])[i] for i in indices(f)) for f in chart[:n]]
    z = linear_rows[-1]
    rows = [z] + [pack([v, 2 * v]) for v in singles]
    parity = [pack([0])] * k + [z]
    for j in range(k):
        tail = 0
        for i in reversed(range(k + 1)):
            v = linear_rows[j * (k + 1) + i]
            if i < k:
                rows.append(pack(t + u for t in terms(tail) for u in terms(v)))
            parity[i] ^= v
            tail ^= v
    rows += parity
    if seed < 0:
        _, S, H = presented(n, s, seed)
        columns = [terms(pack((singles + [0])[i] for i in indices(f))) for f in S]

        def substitute(mon):
            R = [0]
            for q in indices(mon):
                R = [x + y for x in R for y in columns[q]]
            return R

        transformed = [pack(u for m in eq for u in substitute(m)) for eq in H] + [
            pack([v, 2 * v]) for v in singles
        ]
        # Assert equality of actual formal row spans, not just their zeros.
        check = basis(rows)
        assert all(includes(check, r) for r in transformed)
        assert len(check) == len(basis(transformed))
        rows = transformed
    space = basis(y for row in rows for y in multiples(row))
    hist = []
    while True:
        hist.append((len(space), includes(space, linear_rows[k])))
        # Reduce all pivot columns before examining the actual row degrees.
        reduced = []
        for p in sorted(space, reverse=True):
            v = space[p]
            for q, z in reduced:
                if v >> q & 1:
                    v ^= z
            space[p] = v
            reduced.append((p, v))
        for p, v in reduced:
            if degree_row(v) < cap:
                for y in multiples(v):
                    insert(space, y)
        if len(space) == len(reduced):
            break
    # Check every minimal leading monomial. If one is absent even an
    # unreduced Groebner basis cannot occur in this row space.
    unavailable = []
    if k == 4:
        P, F, Y, T, offset = split(chart, n)
        mixed = [
            z ^ pivot_image(P, act(T, x ^ offset) ^ act(Y, z))
            for z in [pivot_image(F, b) for b in range(1 << s)]
            for x in permutation_words(k)
        ]
        _, true = gb(w, mixed, order)

        def symbol(m):
            return (2 if m < 0 else 1) * sum(singles[i] for i in indices(abs(m)))

        unavailable = [m for m in true if symbol(m) not in inv or inv[symbol(m)] not in space]
        if not unavailable:
            assert all(includes(space, pack(symbol(x) for x in f)) for f in true.values())
    lost = sum(1 for row in mon if any((row >> (2 * i)) & 2 for i in range(w)))
    return [(r - lost, t) for r, t in hist], len(unavailable)


def lex4(seed):
    # All non-squarefree pivots have their Boolean reductions available.
    # The accompanying note proves why projecting the RREF iteration is exact.
    chart, signs, H = presented(21, 0, seed)
    n = 21
    d = 4
    order = sorted(points(n, d), reverse=True)
    inv = {t: i for i, t in enumerate(order)}

    def pack(ms):
        r = 0
        for x in ms:
            r ^= 1 << inv[x]
        return r

    def shifts(f):
        if f:
            deg = max(abs(m).bit_count() for m in f)
            for u in points(n, d - deg):
                yield pack(m | u for m in f)

    # In this chart apply each sign translation before comparison.
    def flip(pol):
        f = set()
        for m in pol:
            parts = {0}
            for i in indices(m):
                parts = {v | 1 << i for v in parts} | (parts if signs[i] >> n else set())
            f ^= parts
        return f

    W = basis(v for f in H for v in shifts(flip(f)))
    P, F, forms, T, c = split(chart, n)
    _, ideal = gb(n, [act(T, a ^ c) for a in permutation_words(4)], "lex")
    target = pack(([0] if chart[4] >> n else []) + [1 << j for j in indices(chart[4] % (1 << n))])
    profile = []
    assert not F and forms == [1 << i for i in range(n)] and P == list(range(n))
    highest = pack(m for m in order if m.bit_count() == d)
    while True:
        missing = [m for m in ideal if m >= 0 and inv[m] not in W]
        profile.append((len(W), len(missing), includes(W, target)))
        if not missing:
            break
        reduced = []
        mask = sum(1 << i for i in W)
        for p in sorted(W, reverse=True):
            v = W[p]
            pivots = v & mask ^ (1 << p)
            while pivots:
                t = pivots & -pivots
                v ^= W[t.bit_length() - 1]
                pivots ^= t
            W[p] = v
            reduced.append(v)
        for v in reduced:
            if not v & highest:
                for c in shifts([order[j] for j in indices(v)]):
                    insert(W, c)
        if len(W) == len(reduced):
            break
    return profile


def compare(sign, slack):
    seed = -sign - 1
    free, ideals_by_order = ideals(4, slack, seed, permutation_words(4))
    assert free == [1, 9, 17][:slack]
    assert all(sz == 52 + slack and d == 3 for sz, d, _ in ideals_by_order)
    for order in ("lex", "grlex"):
        cap2, missing2 = formal_mac(4, slack, seed, 2, order)
        assert missing2 > 0 and not cap2[-1][1]
        cap3, missing3 = formal_mac(4, slack, seed, 3, order)
        assert missing3 == (33 if order == "lex" else 0)
        assert cap3[-1][1] == (order == "grlex")
        expected = {
            (0, "lex"): [897, 1346],
            (0, "grlex"): [897, 1346, 1498, 1538],
            (3, "lex"): [1143, 1759],
            (3, "grlex"): [1143, 1781, 1987, 2201],
        }
        assert [v for v, _ in cap3] == expected[slack, order]
        print("signed", sign, slack, order, cap3, "missing", missing3, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument(
        "--degree-four",
        action="store_true",
        help="also certify the upper bound on the original two signed cores (slower)",
    )
    args = parser.parse_args()
    for k in (2, 3):
        scan(k)
        words = solve_by_evaluation(k)
        for seed in (3847, 5290):
            print(k, seed, ideals(k, 2, seed, words))
    print("two positions", [(k, t, two_positions(k, t)) for k in [5, 6, 7] for t in (1, k - 1)])
    aux = ideals(4, 3, 5290, permutation_words(4))
    assert aux[1][-1] == (47, 3, 22)
    print("dense mix", aux)
    for sign in [0, 1]:
        for slack in [0, 3]:
            compare(sign, slack)
    ball, dims = calculate(4, 3, -1, 3)
    print("one-variable steps on the matching span", ball, dims, flush=True)
    assert dims == [0, 12, 245, 2201] and ball[-1][1]
    if args.degree_four:
        for seed in [-1, -2]:
            profile = lex4(seed)
            assert profile[-1][1:] == (0, True)
            print("lex cap four", -seed - 1, profile, flush=True)
