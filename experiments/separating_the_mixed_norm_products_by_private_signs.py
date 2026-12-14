"""Choose deterministic signs on the private table before printing checks."""
from itertools import product

import numpy as np

from lifting_signed_demand_words_by_coordinatewise_squares import (
    products, row_profile, compact_lift,
)


def separate(q, table):
    """Preserve square products and keep r independent residual columns."""
    X = np.asarray(table, dtype=np.int64) % q
    r, n = X.shape
    S = products(q, X)
    U, P = row_profile(q, S)
    available = np.delete(np.arange(n), P)
    _, pick = row_profile(q, X[:, available])
    if len(pick) != r:
        raise ValueError("no disjoint basis")
    J = available[pick]
    work = X[:, J].copy()
    off = X[:, P] @ (U[:len(P)] @ S[:, J] % q) % q
    signs = np.ones(n, dtype=np.int64)
    for i, j in enumerate(J):
        for sign in (1, -1):
            work[:, i] = (sign*X[:, j]-off[:, i]) % q
            if len(row_profile(q, work)[1]) == r:
                signs[j] = sign
                break
        else:
            raise AssertionError("both sign choices failed")
    return signs


def defect(q, X):
    S = products(q, X)
    return len(X)+len(row_profile(q, S)[1])-len(row_profile(q, np.vstack((X, S)))[1])


def hostile(q):
    # The last row already lies in the pure square space.
    a, b, c, d = np.asarray(list(product(range(q), repeat=4)), dtype=np.int64).T
    X = np.vstack((a, b, c, d, (a*b+c*d) % q))
    bad = (1+X[-1]) % q
    assert np.any(bad == 0)
    S = products(q, X)
    assert len(row_profile(q, S)[1]) == len(row_profile(q, np.vstack((S, bad**2 % q)))[1])
    assert defect(q, X) == 1
    Y = X*separate(q, X) % q
    assert defect(q, Y) == 0
    restored = compact_lift(q, (1+Y[-1]) % q, list(Y))
    assert np.all(restored.word == 1) and not restored.ambiguities
    print("quadratic collision", q, X.shape, "ambiguous zeros", int(sum(bad == 0)),
          "changed", np.count_nonzero(np.any(X != Y, axis=0)), "restored zeros", 0)


def check_table(q, G):
    from deterministic_common_zeros_from_irreducible_quadratics import CheckPrint
    from check_signed_private_lifts_of_a_norm_graph_coloring import disguised
    m = G.shape[1]//100 - len(G) + 1
    Y = np.asarray(G, dtype=np.int64) % q
    signs = separate(q, Y[:, m:])
    Y[:, m:] = Y[:, m:]*signs % q
    assert defect(q, Y[:, m:]) == defect(q, Y[:, m-1:]) == 0
    p = CheckPrint(q, Y, 1, [])
    x, rows, order, s = disguised(q, Y, p.local[0].cut, 2, np.random.default_rng(573+q))
    a = compact_lift(q, x, rows)
    assert not a.ambiguities and np.all(a.word)
    assert p.decode((a.word*s)[np.argsort(order)]) == [2]
    print("scaled", q, Y.shape, "changed", int(sum(signs == -1)), "rank", a.rank,
          "restored zeros", 0, "checks", Y.shape[1]-p.rank)


if __name__ == "__main__":
    from deterministic_common_zeros_from_irreducible_quadratics import scaled
    G, _ = scaled()
    for q in (3, 5):
        hostile(q)
        check_table(q, G)
