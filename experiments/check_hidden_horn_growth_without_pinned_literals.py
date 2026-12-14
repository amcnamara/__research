"""Linear scopes and rank growth without a single entailed literal."""
from check_horn_deletions_that_change_under_identical_mixed_rows import close, minimum
from reducing_aliased_coordinates_of_hidden_horn_constraints import (
    checks, decide, quotient, shared_pairs,
)


def even(E):
    x, y, z = E
    return [(x|y|z, v) for v in (0, x|y, x|z, y|z)]


def trial(depth):
    deleted = [1, 2, 4]
    X = [8, 16, 32]
    F = []
    for i, x in enumerate(X):
        F.extend(even([x, deleted[(i+1) % 3], deleted[(i+2) % 3]]))
    fresh = 6
    added = []
    for s in range(depth):
        for i, x in enumerate(X):
            e, y = deleted[(i+s) % 3], 1 << fresh
            fresh += 1
            F.extend((x|y|e, v) for v in (x, y, x|e, y|e))
            X[i] = y
        missing, *rest = even(X)
        F.extend(rest)
        added.append(missing)
    assert all((m & ~7 & ~v).bit_count() <= 1 for m, v in F)
    assert not any(shared_pairs(fresh, F))
    H, r0 = close(fresh, F)
    assert H == set(F+added)
    A, r = checks(fresh, H)
    q = quotient(fresh, A)
    assert not r and all(code >= 2 for code in q.images)
    assert q.count == q.support.bit_count() == 6
    assert len(q.directions) == 3
    assert decide(fresh, H, 3)[0] == "YES"
    if depth <= 3:
        assert minimum(fresh, F)[0] == 3
        assert minimum(fresh, H)[0] >= 2*depth
    print("chain", depth, fresh, len(F), len(H), r0, q.count, len(q.directions))


if __name__ == "__main__":
    for depth in (1, 2, 3, 5, 11):
        trial(depth)
