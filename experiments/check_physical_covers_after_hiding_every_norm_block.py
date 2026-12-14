"""Recover and answer the graph question, with no supplied physical word."""
from hashlib import sha256
from itertools import product

import numpy as np

from check_the_anonymous_norm_graph_on_signed_physical_words import (
    EXPECTED, printed, source, pieces,
)
from deterministic_common_zeros_from_irreducible_quadratics import CheckPrint, scaled
from lifting_a_coloring_on_two_anonymous_signed_norm_systems import (
    Anonymous, attach, fill, read_side, separate, verify,
)
from separating_the_mixed_norm_products_by_private_signs import separate as private_signs


ALTERED = {
    (12, 3): ("324ffa0b01cf0925848c219d322421e59ddef43acaeabea42c6875e4c12000d8",
              "a0aa8094985c2203829690d5809b4ec693606b4ccc60ec8b03aec53c9acf173f"),
    (12, 5): ("15da9e2d4211a3392e8addc67ed405a7ca57a68899891387a75fe380f5e96099",
              "9a5462735c6e784da97d40fb8d9f26d72b23d6409fcd7b92f0b708380c943439"),
}


OUTPUTS = {
    (12, 3): "4dd2a2d0eca94db74dc396873f5fb7f95f8957e6a904620beed9954e3c11f246",
    (12, 5): "d5223441a016b38b46a85924abafe6c384964a070bac8a9c7488b4136bc5a4aa",
    (15, 3): "1a2d817c6eed7603416bf24002b2743fbceaf836136384aab4bce8f5e08d9414",
    (15, 5): "ca9d76cbac7079c0c8752dd7bfeaf2de68219662624ab09fbeca2005adc5ca9e",
    (17, 3): "c1f0913cc09296cd27c5a8087fd01cf58391a884564968299d3ffcbaac6e9242",
    (17, 5): "8e1eacf4e57bf222b8027f305a0eeb01efb7f3b57ca309b08b042f07f46cdaae",
}


def alternative(q, G):
    # Apply deterministic signs to the private table after the longest cut.
    K = G % q
    K[:, 312:] = K[:, 312:]*private_signs(q, K[:, 312:]) % q
    return K


def detached(q, G):
    # Separate alteration. Private sum on the upper reserve vanishes.
    K = G % q
    K[:, 311] = -K[:, :311].sum(axis=1) % q
    b = CheckPrint(q, K, 1, []).upper
    _, _, private, skip, leader = pieces(b)
    private = np.delete(private, skip, axis=0)
    assert not private[:, :312].any() and bool(leader[311]) == bool(312 % q)
    rng = np.random.default_rng(1187+q)
    n = len(leader)
    perm = rng.permutation(n)
    signs = rng.choice((-1, 1), n)
    where = np.argsort(perm)
    pivot = lambda j: int(where[j])

    def sparse(p, x):
        j = pivot(p)
        word = x[perm]*signs*signs[j] % q
        nz = np.flatnonzero(word)
        return j, nz, word[nz]

    ps = [p for i, p in enumerate(b.columns) if i != skip]
    rows = [sparse(p, x) for p, x in zip(ps, private, strict=True)]
    for i in range(311):
        j, k = pivot(i), pivot(311)
        rows.append((j, np.array([j, k]), np.array([1, -signs[j]*signs[k] % q])))
    rng.shuffle(rows)
    labels = (leader[perm] != 0).astype(np.int64)-1
    pairs, _, tails, minimum = attach(q, labels, 1, rows)
    assert set(tails[0]) == set(where[312:])
    count = int(sum(labels[where[:312]] >= 0))
    assert count == (q == 5)
    out = signs % q
    out[where[:312]] = 0
    out[where[311]] = 312*int(signs[where[311]]) % q
    assert not b.residual((out*signs)[where] % q).any()
    used = fill(q, out, pairs)
    assert np.all(out) and used == 311
    unsigned = (out*signs)[where] % q
    assert not b.residual(unsigned).any() and b.old(unsigned) == 1
    print("detached", q, "visible", count, "minimum", minimum, "moves", used)


def hidden_pairs(q):
    # Every pivot of this seven-site reserve is present. The first
    # private table direction ties its total to the rest of the word.
    rows = []
    for p in range(7):
        v = np.array([1]+[1+p % (q-1)]*11)
        rows.append((p, np.array([p]+list(range(7, 18))), v))
    short, large = separate(q, rows)
    assert len(large) == 1 and len(short) == 6
    assert {i for pair in short for i, _ in pair} == set(range(7))
    x = np.zeros(18, dtype=np.uint8)
    fill(q, x, short)
    assert all(x[:7])
    verify(q, rows, x)


def tiny_answer(graph):
    V, E = graph
    # Only a fixture response. The general operation takes a proper coloring.
    assert len(V) <= 5
    for a in product(range(3), repeat=len(V)):
        assignment = dict(zip(V, a))
        if all(assignment[i] != assignment[j] for i, j in E):
            return assignment
    raise AssertionError("bad test graph")


def altered_order(test, colors, left):
    # Swap vertices 0 and 1 on the right, preserving every triangle.
    potentials = test.potentials(colors)
    assert potentials[0] == 0 and potentials[1] == 1
    rev = {edge: j for j, edge in test.chart.edges.items()}
    swap = {0: 1, 1: 0}
    order = test.orders[1]
    wrong = tuple(order[rev[tuple(sorted(swap.get(i, i) for i in test.chart.edges[j]))]]
                  for j in range(len(order)))
    right = test.sides[1]
    assert right.chart(wrong)[0].edges == test.chart.edges
    assert sum(a != b for a, b in zip(order, wrong)) == 26
    # Apply the same permutation first to just the table-to-ray assignment.
    rejected = 0
    for actual, candidate in zip(order, wrong, strict=True):
        if actual == candidate:
            continue
        for sites, _ in right.tables[actual]:
            names = right.observed.labels[sites]
            assert np.any(names == actual) and not np.any(names == candidate)
            rejected += 1
    assert rejected == 390
    # Now consistently permute the right chart, respecting its internal
    # tables. The individual equations still hold, the paired cover fails.
    word, _ = right.materialize(wrong, potentials)
    holes = int(np.count_nonzero((word == 0) & (left == 0)))
    assert holes == 64577
    assert sha256(word).hexdigest() == "167232657ff1af74f304d4afa59f9fbb41dfe74a2c256b3f52bf653a80f3571c"
    print("wrong triangle-preserving alignment", holes, sha256(word).hexdigest())


def exercise(n, G, changed=False):
    labels = list(range(n)) if n < 16 else list(range(12))+[12, 13, 12, 13, 14]
    N = len(source(n)[0])*G.shape[1]
    perm = np.random.default_rng(317).permutation(N)
    sides = []
    for q in (3, 5):
        K = alternative(q, G) if changed else G
        # The old writer checks its own sample word. Send only the matrix.
        stream, _ = printed(q, K, n, perm, labels, expected=ALTERED if changed else EXPECTED)
        side = read_side(q, stream, N, scaled=True)
        counts = tuple(len(T) for T in side.tails)
        assert set(counts) == {32288, 32289} and counts.count(32289) == n-1
        assert all(len(x) == 15 for x in side.tables)
        print("side", q, len(counts), "least overlap", side.minimum,
              "pairs", len(side.pairs), "equations", N-len(side.columns))
        sides.append(side)
    task = Anonymous(*sides)
    colors = tiny_answer(task.graph)
    print(n, "recovered", task.graph, colors)
    assert len(colors) == n-12
    outputs = task.lift(colors)
    for (word, moves), side in zip(outputs, sides):
        print(n, side.observed.q, "physical", N, "moves", moves, "zeros",
              np.count_nonzero(word == 0), "sha256", sha256(word).hexdigest())
        assert sha256(word).hexdigest() == OUTPUTS[n, side.observed.q]
        bad = word.copy()
        bad[0] = (int(bad[0])+1) % side.observed.q
        try:
            verify(side.observed.q, side.columns, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("single-coordinate error escaped")
    if n == 15:
        altered_order(task, colors, outputs[0][0])


if __name__ == "__main__":
    G, _ = scaled()
    for prime in (3, 5):
        hidden_pairs(prime)
        detached(prime, G)
    exercise(12, G, changed=True)
    exercise(15, G)
    exercise(17, G)
