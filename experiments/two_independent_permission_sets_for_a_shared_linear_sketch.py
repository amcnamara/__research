"""Force an identical binary sketch at two graph weights and an empty graph.

The test uses a 25-bit dense sketch on all 39,680 permissions of 32 names.
It does not claim a small-order circuit separation for the four-clique.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from reading_a_sat_word_from_a_short_negative_support import Gates, bits
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions

N, V, R = 14, 32, 25
SIZE = 8 * comb(V, 3)
EDGES = list(combinations(range(5), 2))


def members(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x ^= t


def mask(S):
    return sum(1 << i for i in S)


def syndrome(columns, S):
    z = 0
    for i in members(S):
        z ^= columns[i]
    return z


def coordinates(words):
    # Return one nonzero dependency, or a lookup in the independent columns.
    pivots = {}
    for i, v in enumerate(words):
        row = 1 << i
        while v:
            pos = v.bit_length() - 1
            if pos not in pivots:
                pivots[pos] = (v, row)
                break
            t, j = pivots[pos]
            v ^= t
            row ^= j
        if not v:
            return row, None

    def solve(v):
        row = 0
        while v:
            pos = v.bit_length() - 1
            if pos not in pivots:
                return None
            t, j = pivots[pos]
            v ^= t
            row ^= j
        return row

    return None, solve


def release(columns, A, B, G):
    # The first coordinates belong to B, the second to A.
    old = [columns[j] for j in B] + [columns[j] << R for j in A]
    extra = [columns[j] for j in G]
    diag = [x ^ (x << R) for x in extra]
    dep, _ = coordinates(old + diag)
    if dep is not None:
        C = mask(G[i] for i in members(dep >> len(old)))
        T = mask(B[i] for i in members(dep & ((1 << len(B)) - 1)))
        U = mask(A[i] for i in members(dep >> len(B) & ((1 << len(A)) - 1)))
        assert C and syndrome(columns, C) == syndrome(columns, T) == syndrome(
            columns, U
        )
        return C

    # Duplicate vectors are independent. Move each to just one side.
    newA, newB = A.copy(), B.copy()
    for i, x in enumerate(extra):
        if coordinates(old + [x] + diag[i + 1 :])[0] is None:
            old.append(x)
            newB.append(G[i])
        else:
            old.append(x << R)
            newA.append(G[i])
            assert coordinates(old + diag[i + 1 :])[0] is None
    return newA, newB


def grow(columns, A, B, U):
    # Transfer from A first and add any unused column to make B span U.
    for j in A.copy() + sorted(U - set(A) - set(B)):
        if coordinates([columns[i] for i in B + [j]])[0] is None:
            B.append(j)
            if j in A:
                A.remove(j)
        if len(B) == R:
            break
    assert set(A).isdisjoint(B) and set(A + B) <= U
    solve = coordinates([columns[i] for i in B])[1]
    assert all(solve(columns[i]) is not None for i in U)


def data():
    D = {
        permission_index(V, [a * s, b * t, c * u]): (a * s, b * t, c * u)
        for a, b, c in combinations(range(1, N + 1), 3)
        for s, t, u in product((-1, 1), repeat=3)
    }
    assert len(D) == 8 * comb(N, 3)
    assert all(decode_corner(V, j) == clause for j, clause in D.items())
    return D


def choose(seed):
    rng = Random(seed)
    columns = [2 * rng.getrandbits(R - 1) + 1 for _ in range(SIZE)]
    D = data()
    A, B = [], []
    U = set()
    log = []
    for p in (1, 2):
        batch = set(range(p, p + 10))
        G = [
            i
            for i, c in D.items()
            if i not in U and p in c and not (set(map(abs, c)) & (batch - {p}))
        ]
        done = release(columns, A, B, G)
        if isinstance(done, int):
            return None
        A, B = done
        U.update(i for i, c in D.items() if p in c)
        grow(columns, A, B, U)
        log.append((len(G), len(A), len(B)))

    proposals = []
    for p in range(3, 13):
        G = [
            i
            for i, c in D.items()
            if i not in U
            and p in c
            and not (set(map(abs, c)) & (set(range(3, 13)) - {p}))
        ]
        C = release(columns, A, B, G)
        if not isinstance(C, int) or C.bit_count() <= 1:
            return None
        proposals.append(C)
    for u, v in product((False, True), repeat=2):
        fixed = {1: True, 2: True, 13: u, 14: v}
        if all(
            any(
                all((t > 0) != fixed[abs(t)] for t in D[i] if t != p)
                for i in members(C)
            )
            for p, C in enumerate(proposals, 3)
        ):
            return columns, A, B, proposals, fixed, log
    return None


def complete(columns, A, B, proposals, fixed):
    pads = (30, 31, 32)
    clauses = [
        tuple(t * s for t, s in zip(pads, sig, strict=True))
        for sig in product((-1, 1), repeat=3)
        if sig != (1, 1, 1)
    ]
    clauses.extend((j if value else -j, 30, 31) for j, value in fixed.items())
    palette = [tuple(range(15 + 3 * i, 18 + 3 * i)) for i in range(5)]
    clauses += palette
    for p, (i, j) in enumerate(EDGES, 3):
        clauses.extend(
            (-p, -a, -b) for a, b in zip(palette[i], palette[j], strict=True)
        )
    anchor = mask({permission_index(V, c) for c in clauses})
    allA = mask(A)
    assert allA & mask(B) == 0
    loc = coordinates([columns[i] for i in A])[1]
    far = coordinates([columns[i] for i in B])[1]
    out = []
    for g in range(1 << 10):
        G = mask(i for e in members(g) for i in members(proposals[e]))
        w = g.bit_count()
        first, second = 0, 0
        if w == 6:
            first = mask(A[i] for i in members(loc(syndrome(columns, G))))
        if w > 6:
            first = allA
        if w == 8:
            second = mask(B[i] for i in members(far(syndrome(columns, G ^ first))))
        if w > 8:
            second = mask(B)
        assert not (
            first & second or G & (first | second) or anchor & (G | first | second)
        )
        zero = anchor | G | first | second
        if w in (0, 6, 8):
            assert syndrome(columns, zero) == syndrome(columns, anchor)
        out.append(zero)
    assert all(
        not (y & ~out[g | (1 << i)]) for g, y in enumerate(out) for i in range(10)
    )
    return out


def public_sat(out):
    # Every omitted permission remains one. Give Z3 the signed clauses
    # decoded by their physical positions, with no vertex wire values.
    P = Permissions(V)
    H = [set(members(h)) for h in out]
    system = {}
    for i in set().union(*H):
        system[i] = P.install({i})[0]
    colors = set()
    for choices in product(range(3), repeat=5):
        g = mask(i for i, (u, v) in enumerate(EDGES) if choices[u] != choices[v])
        colors.add(g)
    pure = [mask(i for i, e in enumerate(EDGES) if skip not in e) for skip in range(5)]
    balanced = sorted(g for g in colors if g.bit_count() == 8)
    assert len(balanced) == 15
    count = Counter()
    solver = z3.Solver()
    for g, J in enumerate(H):
        solver.push()
        solver.add([system[j] for j in J])
        status = solver.check()
        yes = any(g & h == g for h in colors)
        assert status == (z3.sat if yes else z3.unsat)
        count[yes] += 1
        if yes:
            word = solver.model()
            assert all(
                z3.is_true(word.eval(system[j], model_completion=True)) for j in J
            )
        solver.pop()
    print(
        "signed graphs, sat, unsat, pure, balanced",
        len(H),
        count[True],
        count[False],
        len(pure),
        len(balanced),
    )
    return pure, balanced


def check_circuit(columns, out, pure, balanced):
    # Every selector chooses between two distinct mandatory conditions:
    # the eight signs of any fixed triple cannot all be compulsory.
    J = set(members(out[-1]))
    untouched = [
        i for i in range(SIZE // 8) if all(8 * i + l not in J for l in range(8))
    ]
    pairs = untouched[: 2 * R]
    spare = untouched[2 * R : 2 * R + 2]
    x = out[0]
    zero = [x] + [out[g] for g in pure + balanced]
    # The first sparse negative is already one generator of the binary
    # space. Each of the other six combinations erases a full triple.
    for k in range(1, 4):
        extra = mask(8 * spare[i] + a for i in members(k) for a in range(8))
        for base in (x, zero[1]):
            zero.append(base | extra)
    other = zero[1 : len(pure) + 1] + zero[-6:]
    checker = Permissions(V)
    for y in other:
        checker.check(set(members(y)), False)

    D = Gates(SIZE)
    # Every prefix reuse is physical. Polarity zero of the sketch is
    # parity of all the input bits, so every proof fixes all raw bits.
    from reading_a_sat_word_from_a_short_negative_support import prepare

    tables = prepare(D, D.X)
    sketch = []
    for k in range(R):

        def terms(k=k):
            for i, tbl in enumerate(tables):
                j = mask(
                    b
                    for b, col in enumerate(columns[5 * i : 5 * i + 5])
                    if (col >> k) & 1
                )
                if j:
                    yield tbl[j]

        sketch.append(D.fold(D.xor, terms()))
    # One triangular nonlinear bank over all shared parities.
    bank = sketch[:2]
    for r in sketch[2:]:
        bank.append(D.xor(r, D.both(bank[-1], bank[-2])))
    meet = [D.any(D.X[8 * i : 8 * i + 8]) for i in pairs]
    root = D.all(D.mux(bank[i], meet[2 * i], meet[2 * i + 1]) for i in range(R))
    # For each output coordinate realize both selectors while demanding
    # all eight clauses on its first triple. The final decision changes.
    unused = [i for i in range(SIZE) if i // 8 not in pairs]
    ins = []
    for i in unused:
        if coordinates([columns[q] for q in ins + [i]])[0] is None:
            ins.append(i)
            if len(ins) == R:
                break
    restore = coordinates([columns[q] for q in ins])[1]
    full = 0
    for c in columns:
        full ^= c
    for j in range(R):
        bad = 255 << (8 * pairs[2 * j])
        for t in (0, 1):
            toggle = restore(full ^ syndrome(columns, bad) ^ (t << j))
            zero.append(bad | mask(ins[i] for i in members(toggle)))
    rows = [bytearray(b ^ 1 for b in bits(z, SIZE)) for z in zero]
    tab = D.evaluate(rows)
    assert all(
        (tab[root] >> i) & 1 == 1 for i in range(1 + len(pure) + len(balanced) + 6)
    )
    for i in range(R):
        j = len(rows) - 2 * R + 2 * i
        assert (tab[root] >> j) & 3 == 1
    for i, g in enumerate(sketch):
        assert all(
            (tab[g] >> j) & 1 == ((syndrome(columns, z) ^ full) >> i) & 1
            for j, z in enumerate(zero)
        )
    live = D.reachable(root)
    seen = D.reachable(root, tab)
    assert all(seen[u] or seen[u ^ 1] for u in D.X)
    visits = [tab[i] for i, z in enumerate(seen) if z]
    probes = ((1 << 6) - 1) << (1 + len(pure) + len(balanced))
    profiles = {val & (probes | 2) for val in visits}
    assert 0 not in profiles
    witness = next(
        c
        for k in range(1, 8)
        for c in combinations([1] + list(members(probes)), k)
        if all(val & mask(c) for val in profiles)
    )
    assert len(witness) >= 2
    print(
        "allocated, live, visited, inputs, selector pairs",
        2 * len(D.left),
        sum(live[D.offset :]),
        len(visits),
        SIZE,
        R,
    )
    print(
        "negative indices, smallest from supplied seven, common negative fails",
        witness,
        len(witness),
    )


def main():
    columns, A, B, proposals, fixed, log = choose(2)
    print("released clauses, A, B", log)
    print("pivotal packages", [q.bit_count() for q in proposals], "fixed", fixed)
    out = complete(columns, A, B, proposals, fixed)
    pure, balanced = public_sat(out)
    check_circuit(columns, out, pure, balanced)


if __name__ == "__main__":
    main()
