"""Joint linear and original-bit questions, then the last real probe."""

from itertools import combinations, product
from random import Random
from types import SimpleNamespace

from answering_small_public_views_of_the_matching_program import Scopes, close_at
from checking_the_same_ternary_list_before_and_after_the_last_release import (
    chain,
    proper_query,
)
from keeping_one_unseen_release_in_the_ternary_strip import Paired, identify, read_pairs
from programming_a_single_ternary_strip_by_matching_requests import evaluate
from releasing_one_vertex_of_a_programmed_matching import Model, valid


def visible(b):
    return [b[i] + b[i + 1] for i in range(0, len(b), 2)]


def holds(answers, rows):
    return all(
        (sum(answers[i] * v for i, v in a.items()) - b) % 3 == 0 for a, b in rows
    )


def from_truth(length, h, rows, want):
    for raw in product(range(2), repeat=2 * length):
        if not any(raw):
            continue
        for t in product(range(3), repeat=h):
            if want.items() <= dict(enumerate(raw + t)).items() and holds(
                visible(raw) + list(t), rows
            ):
                return True
    return False


def exhaustive():
    found = lost = 0
    # One equation on the two visible pairs and a target, with any
    # partial prescription of individual bits. Include dependent rows.
    for a, b, c in product(range(3), repeat=3):
        row = dict(enumerate((a, b, c)))
        for rhs in range(3):
            rows = [(row, rhs)] * 2
            for state in product((-1, 0, 1), repeat=4):
                want = {i: t for i, t in enumerate(state) if t >= 0}
                w = read_pairs(2, 1, rows, want)
                assert bool(w) == from_truth(2, 1, rows, want)
                if w:
                    x, t = w
                    assert want.items() <= dict(enumerate(x)).items()
                    assert any(x) and holds(visible(x) + t, rows)
                    found += 1
                else:
                    lost += 1
    print("truth", found, lost, flush=True)


def zero_sum():
    count = sharp = 0
    # Include unpaired free columns and no intact free pair in some calls.
    for length in range(1, 5):
        for rank in range(min(length, 2)):
            # One nonzero representative for each line.
            for a in product(range(3), repeat=length) if rank else [(0,) * length]:
                if rank and next((x for x in a if x), 0) != 1:
                    continue
                rows = [(dict(enumerate(a)), 0)]
                for fixed in combinations(range(2 * length), 2 * (length - rank) - 1):
                    want = dict.fromkeys(fixed, 0)
                    z, b = read_pairs(length, 0, rows, want)
                    assert any(z) and not b and holds(visible(z), rows)
                    count += 1
        for rank in range(length + 1):
            rows = close_at(dict.fromkeys(range(rank), 0))
            forced = dict.fromkeys(range(2 * rank, 2 * length), 0)
            assert read_pairs(length, 0, rows, forced) is False
            sharp += 1
    rng = Random(1854)
    for length in range(3, 11):
        for r in range(2, length):
            for _ in range(10):
                a = [
                    (dict(enumerate(rng.choices(range(3), k=length))), 0)
                    for _ in range(r)
                ]
                fixed = rng.sample(range(2 * length), 2 * (length - r) - 1)
                z, _ = read_pairs(length, 0, a, dict.fromkeys(fixed, 0))
                assert any(z) and holds(visible(z), a)
                count += 1
    print("zero sum", count, "sharp", sharp, flush=True)


def aliases(s, L, case):
    h = 2 * s * s
    A = Paired(Model(s, chain(h, case)), L)
    M = A.M
    B, signs, sets, probes = A.matrix()
    owners = A.owners()

    def control(j):
        return owners.get(j % M.B + 1)

    assert all(len({control(j) for j in row} - {None}) <= 1 for row in sets)

    def sparse_request(asked):
        return SimpleNamespace(
            B=B,
            signs=signs,
            rows=sets,
            fixed={},
            observed=[
                (a - len(M.cnf) - len(A.extra), b, z)
                for (a, b), z in zip(probes, asked)
            ],
        )

    # From all but one release to all of them on the SAME matrix.
    for k in (L - 1, L, L + 1):
        X, fixed = identify(sparse_request([0] * k))
        u = X.prefix(fixed)
        assert bool(u) == (k < L or (case < 2 and (k == L or not case)))
        if u:
            bits = [u[j + 1] for j in range(M.B)]
            x = bits + [1 - z for z in bits]
            assert evaluate(x, signs, sets)
            assert all(
                x[a - len(M.cnf) - len(A.extra)] + x[b] == 0 for a, b in probes[:k]
            )
    for t in range(3):
        pins = dict.fromkeys(range(L), 0) | {L: t}
        w = A.prefix(pins)
        assert (w is False) == (case == 2 or case != t)
    print("alias", h, L, case, B, len(sets), flush=True)
    return A


def overlapping():
    A = aliases(3, 3, 2)
    M = A.M
    K = Scopes(M)
    target = [2] * M.h
    rows = close_at({A.length + i: t for i, t in enumerate(target)})
    n = 0
    for a, b in combinations(range(A.count), 2):
        request = rows + [({0: 1, 1: 1, 2: 1}, 0)]
        w = A.earlier({M.digits[i][0]: 0 for i in (a, b)}, request, scopes=K)
        assert w and valid(w, M.cnf + A.extra)
        z = [w[d] for d, _ in M.digits[: A.count]]
        assert any(z) and z[a] == z[b] == 0 and holds(visible(z) + target, request)
        n += 1
    # A contradictory local request is decided even with rank one.
    i = M.digits[0][0]
    assert A.earlier({i: 0, M.digits[A.count][0]: 1}, request, scopes=K) is False
    # A sum of one cannot be smuggled past the alias by swapping digits.
    assert A.earlier({M.digits[0][1]: 1}, request, scopes=K) is False
    # With two full zero tests, a third pair fixing both members is outside.
    q = rows + close_at({0: 0, 1: 0})
    assert A.earlier({M.digits[i][0]: 0 for i in (4, 5)}, q, scopes=K) is None
    x = A.earlier({M.digits[4][0]: 0}, q, scopes=K)
    assert x and x[M.digits[5][0]] == 1
    for seed in (37, 38):
        # Proper, unaliased helper naming on the circuit print. The added
        # unit/equality clauses are charged in proper_query via M.cnf.
        M.cnf.extend(A.extra)
        print(
            "proper",
            seed,
            *proper_query(
                M,
                x,
                {i: v for i, v in enumerate([0, 0, 0, 0, 0, 1] * 3 + target)},
                seed,
            ),
            flush=True,
        )
        del M.cnf[-len(A.extra) :]
    print("two distinct zeros", n, flush=True)


if __name__ == "__main__":
    exhaustive()
    zero_sum()
    for case in range(3):
        aliases(2, 2, case)
    overlapping()
