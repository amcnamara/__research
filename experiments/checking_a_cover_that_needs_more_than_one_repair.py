"""Test literal list extraction and the incidence hypotheses before the asymptotic counting step."""

from collections import Counter
from itertools import combinations, product
from math import isqrt
from random import Random
from types import SimpleNamespace

from checking_one_affine_repair_without_repeated_bits import signed
from checking_the_scope_of_one_coordinate_at_a_time import renamed
from extracting_a_source_word_from_a_list_of_literal_repairs import (
    candidates,
    layout,
    margin,
    solve,
    successors,
    table,
)
from masking_every_primary_site_with_distinct_pairs import Matrix, schedule
from recovering_a_source_word_from_one_unary_change import Robust, valid


def expansion():
    # Directly enumerate the small cuts. Use multiplicity for the
    # spectral comparison and distinct non-self neighbours for markers.
    side = 4
    succ = successors(side)
    E = []
    for v in range(16):
        x, y = divmod(v, side)
        for b in (0, 1):
            E.extend(
                [
                    (v, (x + 2 * y + b) % side * side + y),
                    (v, x * side + (y + 2 * x + b) % side),
                ]
            )
        assert v not in succ(v) and len(succ(v)) <= 9
    A = list({(i, j) for i, j in E} | {(j, i) for i, j in E})
    assert all(v == w or w in succ(v) for v, w in A)
    for subset in range(1, 1 << 15):
        out = sum(((subset >> x) ^ (subset >> y)) & 1 for x, y in E)
        assert out * 5 >= 2 * min(subset.bit_count(), 16 - subset.bit_count())
        ends = sum(
            1
            for x in range(16)
            if subset >> x & 1 and any(not subset >> i & 1 for i in succ(x))
        )
        assert out <= 8 * ends
    print("cuts", 32767, len(E), flush=True)


def placement():
    n, L, T, Q, H, S = layout(7)
    K = margin(n)
    rnd = Random(16)
    U = set()
    for p, r in L.values():
        assert r not in S(p) and p not in S(r)
        U.update((p, r))
    for tr, d in T:
        U.update((*tr, d))
    for tr in Q:
        U.update(tr)
    assert min(U) >= H.size and max(U) < n // 10
    assert len(U) == 2 * len(L) + 4 * (len(T) + len(Q))
    for _ in range(2000):
        d = rnd.randrange(n)
        e = rnd.choice(sorted(S(d)))
        a, b = sorted(rnd.sample(range(n // 2, n), 2))
        if {a, b}.isdisjoint(S(d) | {d}):
            assert schedule(n, (e, a, b), d, H, S) == (a,)
        # Interior labels continue to emit the same bit after displacement.
        r = rnd.randrange(n.bit_length())
        pos = (2 * r + 1) * (4 * K + 20) + 2 * K
        assert H[pos - K] == H[pos + K] == (r, 1)
        if {pos, a, b}.isdisjoint(S(d) | {d}):
            assert (pos in schedule(n, (pos, a, b), d, H, S)) == (not (d >> r) & 1)
        i = rnd.randrange(n)
        j = (rnd.randrange(n // 2, n) // 2) * 2
        d = (i - j) % n
        if len({i, j, j + 1, d}) == 4 and not {i, j, j + 1} & S(d):
            assert j in schedule(n, (i, j, j + 1), d, H, S)
    print("layout", isqrt(n), n, K, len(U), H.size, flush=True)


def toy(side):
    if side == 2:
        return 3, (4, {1: (0, 2), 2: (1, 3)}, {}, [], {}, successors(2))
    if side == 4:
        return 5, (
            16,
            {t + 1: (t, t + 5) for t in range(5)},
            {((10, 11, 12), 13): 3},
            [(5, 6, 7, 8)],
            {14: (0, 0), 15: (0, 1)},
            successors(4),
        )
    return 3, (6, {t + 1: (t, t + 3) for t in range(3)}, {}, [(0, 1, 2, 3)], {}, 2)


def literal(entry, w, i):
    t = entry.get(i, i)
    return int(t) if isinstance(t, bool) else w[abs(t)] ^ (t < 0)


def wrapped(D, seed):
    base, _ = D.columns()
    g = next(i for i, (name, _) in D.gates.items() if name == "twins")
    # Pin two actual masks to zero. A single old site chosen here
    # depends on four masks and three primary bits. Both readings occur.
    a, b = D.m + 2, D.m + 6
    T = {x: D.apply(x) for x in base if not (x >> (a - 1) & 1 or x >> (b - 1) & 1)}
    assert {w[g] for w in T.values()} == {0, 1}
    keep = [D.apply((1 << (a - 1)) | p) for p in (1, 2)]
    fail = D.apply((1 << (a - 1)) | 3)
    assert not valid(D.A, fail)
    F, A, M = renamed(D.F, D.A, D.H, seed)
    entries = []
    for t, w in enumerate(keep):
        entry = {}
        for j in range(1, D.H + 1):
            if w[j] == fail[j]:
                entry[j] = bool(w[j])
            else:
                entry[j] = g * (1 - 2 * (w[j] ^ t))
        entries.append(entry)

    def relabel(w):
        return {abs(M[j]): v ^ (M[j] < 0) for j, v in w.items()}

    def relit(j, x):
        if isinstance(x, bool):
            return bool(x ^ (M[j] < 0))
        return M[abs(x)] * (1 - 2 * ((x < 0) ^ (M[j] < 0)))

    signed_entries = [
        {abs(M[j]): relit(j, v) for j, v in entry.items()} for entry in entries
    ]
    census = Counter()
    for w in T.values():
        inp = relabel(w)
        assert valid(F, inp) and valid(A, inp)

        def passes(entry, inp=inp):
            z = {i: literal(entry, inp, i) for i in inp}
            return (
                valid(F, z)
                and valid(A, z)
                and any(inp[j] != z[j] for j in (abs(M[a]), abs(M[b])))
            )

        mask = tuple(map(passes, signed_entries))
        assert sum(mask) == 1
        census[mask] += 1
    log = [0, 0]
    pairs = toy(0)[1][1]
    for entry in entries:
        trial = next(
            (w for w in candidates(D, pairs, entry, 7, log) if w[1] + w[2] < 2), None
        )
        assert trial
    print(
        "cover",
        seed,
        tuple(M[i] for i in (a, b, g)),
        sorted(census.items()),
        log,
        flush=True,
    )


def inventory(D):
    # Check all old words by direct evaluation for every partial mask
    # with the four special indices either all fixed or all free.
    base, C = D.columns()
    U = {p: i for i, p in enumerate(base)}
    linear = {i: f for f, i in D.forms.items()}
    counts = Counter()
    for j in range(1, D.N + 1):
        labels, T = table(D, linear, j)
        assert all(
            (T >> sum((w >> (i - 1) & 1) << k for k, i in enumerate(labels)) & 1)
            == (C[j] >> z & 1)
            for z, w in enumerate(base)
        )
    for p in (0, 1, 2, 4, 5, 6):
        for f in product((-1, 0, 1), repeat=D.n):
            if len({i < 0 for i in f[:4]}) != 1:
                continue
            free = [1 << (D.m + i) for i, t in enumerate(f) if t < 0]
            b = p | sum(1 << (D.m + i) for i, t in enumerate(f) if t == 1)
            ids = [
                U[b | sum(x for i, x in enumerate(free) if z >> i & 1)]
                for z in range(1 << len(free))
            ]
            for col in C.values():
                tab = [col >> i & 1 for i in ids]
                q = [
                    (i, j)
                    for i, j in combinations(range(len(free)), 2)
                    if tab[0] ^ tab[1 << i] ^ tab[1 << j] ^ tab[(1 << i) | (1 << j)]
                ]
                counts[len(q)] += 1
                assert len(q) in (0, 1, 3, 5)
                if len(q) == 3:
                    assert sum(tab) * 2 == len(tab)
                if not q:
                    assert sum(tab[0] ^ tab[1 << i] for i in range(len(free))) <= 2
    print("sites", sorted(counts.items()), flush=True)


def sparse():
    # Only the queried positions from the large grammar. Compress mask
    # indices to consecutive positions so the packed linear forms fit.
    # Hold both keys at zero and use the same bank and mask positions for
    # opposite source units. This is an extraction test, not a solver.
    choices = []
    for sign in (-1, 1, 0):
        F = [
            (u, a * 2, b * 3)
            for u, a, b in product((-1, 1), repeat=3)
            if sign in (0, u)
        ]
        R = Robust(3, F)
        m = R.n + 2
        pairs = {i: (2 * i - 2, 2 * i - 1) for i in range(1, m + 1)}
        forms = {1 << i: i + 1 for i in range(3 * m)}
        B, C = {}, {}

        def name(x, forms=forms):
            return forms.setdefault(x, len(forms) + 1)

        for i, (a, b) in pairs.items():
            B[i] = 1 << (m + a) ^ 1 << (i - 1)
            C[i] = 1 << (m + b) ^ 1 << (i - 1)
            name(B[i])
            name(C[i])
        args = tuple(name(B[i] ^ C[1]) for i in (1, 2, 3))
        g = len(forms) + 1
        D = SimpleNamespace(m=m, forms=forms, gates={g: ("twins", args)}, N=g, H=g)
        base = {1: 0, 2: 0}
        if sign:
            witness = {1: int(sign > 0), 2: 0, 3: 0}
            assert valid(F, witness)
            base.update({i + 2: b for i, b in R.extend(witness).items()})
        else:
            base.update(dict.fromkeys(range(3, m + 1), 0))
        entries = []
        for phase in (0, 1):
            entry = {}
            for i, (p, _) in pairs.items():
                entry[forms[1 << (m + p)]] = False
                entry[forms[B[i]]] = (-g if phase else g) if i == 3 else bool(base[i])
            entries.append(entry)
        ls = [0, 0]

        def decode(primary, R=R):
            return R.decode({i - 2: b for i, b in primary.items() if i > 2})

        result = solve(D, pairs, entries, 7, decode, lambda w, F=F: valid(F, w), ls)
        assert (result is not None) == bool(sign)
        if sign:
            choices.append((m, g, result[1]))
        print("compressed", sign, m, g, result, ls, flush=True)
    assert choices[0][:2] == choices[1][:2] and choices[0][2] != choices[1][2]


if __name__ == "__main__":
    sparse()
    expansion()
    placement()
    m, data = toy(0)
    D = Matrix(m, data)
    inventory(D)
    for seed in (37, 38):
        wrapped(D, seed)
    m, data = toy(4)
    D = Matrix(m, data, [(3, -4, 5)])
    for seed in (37, 38):
        signed(D, seed)
