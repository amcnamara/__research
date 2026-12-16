"""Read the connected examples that broke both previous compilations.

The reader uses only the characteristic-two branch spaces and answers
from a single greedy chain. The regression includes actual signed source
addresses, counts every recomputation, and uses the exact projection to
these addresses. No raw packet of this size is materialized.
"""

from itertools import product
from random import Random

from choosing_the_next_pair_from_unfinished_signed_clauses import (
    Calls,
    decode,
    edge,
    labels,
    read,
)
from hiding_the_forced_prefix_in_connected_ternary_clauses import body
from sifting_live_prefixes_with_products_of_unfinished_clauses import (
    Pass,
    contains,
    verifies,
)
from testing_parity_equations_on_unfinished_clause_products import encode


def greedy(n, C, order=None):
    if order is None:
        order = list(range(1, n + 1))
    T = Pass(n, C, order, 1)
    x = T.start
    w = [0] * n
    for i, j in enumerate(order):
        b = int(not contains(T.branches[i][0], x))
        if not contains(T.branches[i][b], x):
            return None
        x &= T.options[i][b][0]
        w[j - 1] = b
    if verifies(C, w):
        return 0, tuple(w)
    return None


def connected(r):
    n, C = body(r)
    Q = Calls(n, C)
    a, F = decode(Q.H, 2, Q.run(2))
    assert (a, F) == (n, C)
    queries = Q.queries
    Y, ok = labels(a, F, Q.t, greedy)
    assert ok
    # The complementary threshold reads off a full packed witness.
    full = {i: b ^ 1 for i, b in Y.items()}
    x = [full[i] for i in range(n)]
    assert verifies(Q.P, full) and verifies(C, x)
    assert x[:r] == [int(i != 1) for i in range(r)]
    assert x[r : 2 * r] == [0, 0] + [1] * (r - 2)
    assert x[2 * r : 3 * r] == x[:r]
    assert x[3 * r : n] == [0] * r
    assert read(Q.H, 2, Q.run(2), greedy) == (1, Q.D + 1, 1, 1)
    u = 2 * Q.D - 1
    assert read(Q.H, u, Q.run(u), greedy) == edge(Q.D, u, Y.get(Q.D - 1, 0))
    assert Q.queries == 3 * queries
    print(
        "connected",
        r,
        Q.t,
        Q.H,
        "queries",
        queries,
        "charged",
        (2 * Q.D - 2) * queries,
        flush=True,
    )


def systems():
    rng = Random(1871)
    live = 0
    for n in range(1, 10):
        for _ in range(40):
            E = [
                rng.sample(range(1, n + 1), rng.randint(1, min(4, n)))
                for _ in range(rng.randint(0, n + 4))
            ]
            b = rng.choices((0, 1), k=len(E))
            C = encode(E, b)
            # Split a forbidden tuple on one more bit whenever possible.
            # Duplicate other tuples and scramble the rows.
            mixed = []
            for c in C:
                if not rng.randrange(5):
                    mixed.append(c)
                a = rng.randrange(1, n + 1)
                if a in c or -a in c or rng.randrange(3):
                    mixed.append(c)
                else:
                    mixed.extend([c + (a,), c + (-a,)])
            rng.shuffle(mixed)
            yes = any(verifies(C, w) for w in product(range(2), repeat=n))
            order = rng.sample(range(1, n + 1), n)
            assert bool(greedy(n, mixed, order)) == yes
            live += yes
    print("split parity", live, 360 - live)


if __name__ == "__main__":
    systems()
    for r in (12, 13, 16, 20, 25, 32):
        connected(r)
