"""Public paired trials. No part of the generating chart enters read()."""

from random import Random

from a_singular_choice_that_no_independent_square_basis_can_see import chart
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,
    Selector,
    calls,
    controls,
    packet,
    probe,
    score,
)
from checking_the_signed_ternary_square_witness import (
    I,
    grid,
    printed_rows,
    transformed,
)
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read
from finding_a_cover_by_one_ternary_equation_per_square import read as prior
from lifting_the_three_colour_trials_to_every_signed_row import force


def chain(T, k, e, g):
    q = len(T) // 3
    U = [(x + i * q, y + i * q, z + i * q) for i in range(k) for x, y, z in T]
    for j in range(k - 1):
        for t in range(3):
            l = 3 * (j * q + e) + t
            r = 3 * ((j + 1) * q + g) + t
            x, y, z = U[l]
            a, b, c = U[r]
            U[l] = (x, b, z)
            U[r] = (a, y, c)
    return U


def missing():
    R = Random(3)
    for _ in range(13):
        T = chart(5, R, True)
    return T


def ring(k):
    T = missing()
    for j in range(k):
        q = len(T) // 3
        T.extend((x + q, y + q, e + q) for x, y, e in grid(3))
    old = T[:]
    cycle = [0] + [31 + 54 * j for j in range(k)]
    for i, e in enumerate(cycle):
        for c in range(3):
            x, _, _ = old[e * 3 + c]
            v = old[3 * cycle[(i + 1) % len(cycle)]][1] // 3
            T[e * 3 + c] = (x, 3 * v + ((c - 1) % 3 if i == k else c), e)
    return T


def tree(n):
    # Balanced sites contribute no net shift. Incoming and outgoing
    # colours at every pair of separating arcs must coincide up to the
    # one minus-one shift on return to the five-cell piece.
    T = missing()
    for j in range(n):
        q = len(T) // 3
        T.extend((x + q, y + q, e + q) for x, y, e in grid(3, I))
        a = 0 if not j else 30 + 54 * ((j - 1) // 2) + 6 * (1 + j % 2)
        b = q + 1
        for i in range(3):
            x, y, e = T[3 * a + i]
            z, t, h = T[3 * b + i]
            T[3 * a + i] = x, t, e
            T[3 * b + i] = z, 3 * (y // 3) + ((i - int(not j)) % 3), h
    return T


def live():
    last = []
    for t, T in [
        ("closed", grid(4)),
        ("inside", chain(grid(4), 2, 6, 0)),
        ("across", chain(grid(3), 2, 0, 6)),
        ("long", chain(grid(3), 5, 0, 6)),
    ]:
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            literal = K[4 if t in ("closed", "inside") else 1]
            L = []
            W = read(C, literal, L)
            assert W
            if t != "long":
                assert prior(C, literal) is None
            print(t, len(C), seed, literal, L, flush=True)
            if t == "closed":
                X = W | {len(W) + 1: 0, len(W) + 2: 0}
                D = force(C, literal)
                assert score(D, X) == 0 and score(force(C, K[1]), X) == 1
                S = Selector(X, D, seed - 37)
                j = 2 * len(X)
                assert S.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[j + 1])
    return last


def trials():
    for fun, k in ((ring, 1), (ring, 2), (ring, 8), (tree, 3), (tree, 7)):
        T = fun(k)
        for seed in (37, 38):
            C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
            for i in range(3):
                literal = K[3 * i + 1]
                L = []
                W = read(C, literal, L)
                if i == 1:
                    assert W is False and L[-1] == ("table", 9, 0)
                    assert prior(C, literal) is None
                    print(fun.__name__, k, len(C), seed, literal, L, flush=True)
                else:
                    assert W
                    X = W | {len(W) + 1: 0, len(W) + 2: 0}
                    assert (
                        not score(force(C, literal), X)
                        and score(force(C, K[4]), X) == 1
                    )


if __name__ == "__main__":
    controls()
    out = live()
    trials()
    calls(packet(), out)
