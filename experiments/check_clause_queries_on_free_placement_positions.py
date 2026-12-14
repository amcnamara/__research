"""Both marker orientations on maximal columns, and a mixed cubic query basis."""

from collections import Counter
from itertools import combinations, product
from random import Random

from common_signs_after_a_conditional_cut_exposure import signed_rows
from degree_of_a_common_planted_column_factor import walsh
from shared_nonlinear_queries_on_maximal_activations import (
    affine_test,
    at,
    grow,
    permission,
    price,
    read_probe,
    restrict,
    split,
    systematic,
)
from visible_clauses_on_two_fixed_demand_matrices import Public
from weighted_cut_paths_in_a_planted_tseitin_test import bits, graph


def direct_truth(p, trial):
    """One bit per assignment. Reconstruct every permission independently
    by testing whether each literal in its signed DIMACS slot fails.
    """
    n = p.n - 1
    ones = (1 << (1 << n)) - 1
    columns = [ones if trial else 0]
    for j in range(n):
        stride = 1 << j
        columns.append((((1 << stride) - 1) << stride) * (ones // ((1 << (2 * stride)) - 1)))

    def monomial(mask):
        t = ones
        for j in bits(mask):
            t &= columns[1 + j]
        return t

    events = []
    for c in p.clauses:
        hit = ones
        for lit in c:
            y = columns[abs(lit) - 1]
            hit &= y if lit < 0 else y ^ ones
        f = permission(c, trial)
        z = 0
        for t in f:
            z ^= monomial(t)
        assert z == hit
        events.append(hit)
    return columns, events


def fixture(p, trial):
    a, b = tuple(range(2, 16, 2)), tuple(range(3, 16, 2))
    quad = p.mask([(-i, -j, r) for i, j in zip(a, b, strict=True) for r in (1, -1)])
    cubic = p.mask(
        [
            (-i, -j, -v)
            for k, (i, j) in enumerate(zip(a, b, strict=True))
            for v in (a[(k + 1) % 7], b[(k + 1) % 7])
        ]
    )
    dummy = p.mask([(2 * trial - 1, 2, 4)])
    raw = [cubic, quad ^ cubic]
    for i in range(2, 16):
        j = 2 if i != 2 else 3
        bit = p.mask([(-i, u, v * j) for u, v in product((1, -1), repeat=2)])
        raw.append(quad ^ cubic ^ bit ^ dummy)
    polynomials = [read_probe(p, m, trial) for m in raw]
    assert all(max(t.bit_count() for t in f) == 3 for f in polynomials)
    assert list(map(len, split(polynomials))) == [1, 1]
    assert all((f ^ polynomials[1]) == {1 << i} for i, f in enumerate(polynomials[2:]))
    assert (polynomials[1] ^ polynomials[0]) == {3 << (2 * i) for i in range(7)}
    assert sum(m.bit_count() % 2 for m in raw) == 14
    words = [1 - 2 * at(polynomials[0] ^ polynomials[1], x) for x in range(1 << 14)]
    assert set(map(abs, walsh(words))) == {128}
    return a, raw, polynomials


def bits_of(x, n):
    return tuple((x >> j) & 1 for j in range(n))


def public_control(p, trial):
    a, raw, fs = fixture(p, trial)
    fsa = [read_probe(p, m, trial, activations=True) for m in raw]
    for mask, f, g in zip(raw, fs, fsa, strict=True):
        assert f ^ g == ({0} if mask.bit_count() % 2 else set())
    columns, events = direct_truth(p, trial)
    assert len(events) == 3640
    for k, m in enumerate(raw):
        view = 0
        for j in bits(m):
            view ^= events[j]
        if k == 1:
            base = view
        if k >= 2:
            assert view ^ base == columns[k - 1]
    chart = systematic([3 << (2 * i) for i in range(7)])
    assert tuple(chart) == tuple(i - 2 for i in a)
    g = graph(split=True)

    def place(order):
        return p.mask(
            tuple(y if abs(y) == 1 else (1 if y > 0 else -1) * order[abs(y) - 2] for y in c)
            for c in signed_rows(g, 0, sibling=1 - trial)
        )

    bad = place(a)
    naive = place(tuple(range(2, 9)))
    wrong = p.trial(bad, 0, trial)
    assert p.decode(wrong)[1] == {1: trial}
    assert all(p.project(p.trial(bad, 0, 1 - trial), (1 - trial,) + (0,) * 14))
    for flip in (0, 37, 127):
        o = sum(2 << (2 * j) for j in bits(flip))
        generated = [grow(14, fs, o, enumerate_all=mode) for mode in (False, True)]
        assert list(map(len, generated)) == {0: [7, 7], 37: [6, 6], 127: [6, 7]}[flip]
        for discovered in generated:
            check_chart(14, fs, o, discovered)
            if len(discovered) == g.m:
                # The instance must use these pivot addresses even if their
                # order or the associated vectors differ from our control.
                support = place([j + 2 for j in discovered])
                actual = p.trial(support, 0, trial)
                assert all(p.project(p.trial(support, 0, 1 - trial), (1 - trial,) + (0,) * 14))
                for z in range(128):
                    x = restrict(o, discovered, z)
                    losses = sum(
                        ((z & t).bit_count() + int(i == g.defect)) % 2
                        for i, t in enumerate(g.stars)
                    )
                    assert p.project(actual, (trial,) + bits_of(x, 14)).count(0) == losses > 0
        if flip == 127:
            assert list(generated[1])[-1] == 13
        aff = [affine_test(f, o, chart) for f in fs]
        affa = [affine_test(f, o, chart) for f in fsa]
        pairs = set()
        changed = 0
        calls = Counter()
        for z in range(128):
            x = restrict(o, chart, z)
            assert sum(((x >> (2 * j)) & 1) << j for j in range(7)) == z
            # Full maximal activation, with no owner supplied to the query evaluator.
            permissions = sum(((hit >> x) & 1) << j for j, hit in enumerate(events))
            assert permissions.bit_count() == 455
            active = permissions ^ ((1 << len(events)) - 1)
            full = (trial,) + bits_of(x, 14)
            rhs = p.trial(active, 0, trial)
            assert all(p.project(rhs, full))
            rows, pins = p.decode(rhs)
            assert pins == {1: trial} and p.mask(rows) == active
            losses = sum(
                ((z & t).bit_count() + int(i == g.defect)) % 2 for i, t in enumerate(g.stars)
            )
            assert p.project(wrong, full).count(0) == (bad & permissions).bit_count() == losses > 0
            changed += int((naive & permissions).bit_count() != losses)
            reply = tuple((permissions & m).bit_count() % 2 for m in raw)
            assert reply == tuple(at(f, x) for f in fs)
            assert reply == tuple(((z & m).bit_count() + b) % 2 for m, b in aff)
            assert tuple((active & m).bit_count() % 2 for m in raw) == tuple(
                ((z & m).bit_count() + b) % 2 for m, b in affa
            )
            q, c = reply[0] ^ reply[1], reply[0]
            assert q == (z & ~flip).bit_count() % 2
            assert c == (z & ~flip & ((flip >> 1) | (flip << 6))).bit_count() % 2
            pairs.add((q, c))
            # Second query depends on the first. Recover the actual original word.
            i = 2 + reply[0]
            calls[reply[0], reply[i]] += 1
            assert sum((v ^ reply[1]) << j for j, v in enumerate(reply[2:])) == x
        assert len(pairs) == {0: 2, 37: 4, 127: 1}[flip]
        assert changed > 0
        print(
            "trial,offset,quadratic/cubic outcomes,wrong pivot count,paths",
            trial,
            flip,
            len(pairs),
            changed,
            sorted(calls.values()),
        )


def check_chart(n, fs, o, chart):
    names = list(chart)
    k = len(names)
    for j in range(k):
        assert all((u >> names[j]) & 1 == int(i == j) for i, u in enumerate(chart.values()))
    restrictions = [affine_test(f, o, chart) for f in fs]
    # Degree at most three. We check enough values to determine every coefficient.
    for size in range(4):
        for indices in combinations(range(k), size):
            z = sum(1 << i for i in indices)
            x = restrict(o, chart, z)
            assert x < 1 << n
            assert all(
                at(f, x) == (b ^ ((m & z).bit_count() % 2))
                for f, (m, b) in zip(fs, restrictions, strict=True)
            )


def families():
    rng = Random(30019)
    table = Counter()
    for n in (6, 9, 12):
        pool = {j: [sum(1 << v for v in js) for js in combinations(range(n), j)] for j in (1, 2, 3)}
        for a, b in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 2)):
            for _ in range(6):
                o = rng.randrange(1 << n)
                fs = [frozenset(rng.sample(pool[1] + pool[2], n)) for _ in range(a)]
                fs.extend(frozenset(rng.sample(pool[1] + pool[2] + pool[3], n)) for _ in range(b))
                aa, bb = map(len, split(fs))
                counts = []
                for exhaustive in (False, True):
                    chart = grow(n, fs, o, enumerate_all=exhaustive)
                    check_chart(n, fs, o, chart)
                    k = len(chart)
                    assert n <= price(aa, bb, k, enumerate_all=exhaustive)
                    counts.append(k)
                table[(counts[0] > counts[1]) - (counts[0] < counts[1])] += 1
    assert sum(table.values()) == 90
    print("constructive dimension compared to exact one-step extension", sorted(table.items()))
    for n in (24, 48):
        fs = [
            frozenset((1 << j) | (1 << ((j + 1) % n)) | (1 << ((j + step) % n)) for j in range(n))
            for step in (2, 5)
        ]
        fs.append(frozenset(3 << j for j in range(0, n, 2)))
        chart = grow(n, fs)
        check_chart(n, fs, 0, chart)
        print("larger cyclic families", n, len(chart))
    # All pair products leave affine dimension at most one, though two
    # assignment queries suffice to read each individual product.
    allpairs = [frozenset([sum(1 << j for j in pair)]) for pair in combinations(range(9), 2)]
    assert len(grow(9, allpairs)) == 1


if __name__ == "__main__":
    families()
    p = Public(15)
    for trial in (0, 1):
        public_control(p, trial)
