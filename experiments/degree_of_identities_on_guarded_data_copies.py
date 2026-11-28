"""Check projected native witnesses and the first degree of an exact data identity."""

from itertools import combinations

from full_affine_hull_on_a_native_gap_image import (
    bitword, chain_table, compile_chains, evaluate, nae, rank, signs,
)


def source_solutions(source):
    n = max(abs(lit) for row in source for lit in row)
    return n, {bitword(word) for word in signs(n) if all(nae(evaluate(row, word)) for row in source)}


def native_two_copy_projection(source, table):
    edges = list(zip(range(len(source) - 1), range(1, len(source))))
    chains, public = compile_chains(source, edges)
    n, _ = source_solutions(source)
    projected = set()
    for word in signs(public):
        if all(table[evaluate(chain, word)] for chain in chains):
            projected.add(bitword(word[:2 * n]))
    return projected


def active_leaf_projection(n, good, copies):
    mask = (1 << n) - 1
    return {
        word for word in range(1 << (n * copies))
        if any(((word >> (n * i)) & mask) in good for i in range(copies))
    }


def evaluation_rank(sites, projected, degree):
    monomials = {
        sum(1 << site for site in indices): 0
        for size in range(degree + 1) for indices in combinations(range(sites), size)
    }
    for position, word in enumerate(sorted(projected)):
        # The nonzero evaluations are precisely the submasks of this data word.
        submask = word
        while True:
            if submask in monomials:
                monomials[submask] |= 1 << position
            if submask == 0:
                break
            submask = (submask - 1) & word
    return rank(monomials.values()), len(monomials)


def check(name, source, copies, first_degree, counts, ranks, table):
    n, good = source_solutions(source)
    raw_projection = native_two_copy_projection(source, table)
    expected = active_leaf_projection(n, good, 2)
    assert raw_projection == expected
    if copies == 4:
        half_mask = (1 << (2 * n)) - 1
        projected = {word for word in range(1 << (4 * n))
                     if (word & half_mask) in raw_projection or (word >> (2 * n)) in raw_projection}
    else:
        assert copies == 2
        projected = raw_projection
    assert projected == active_leaf_projection(n, good, copies)
    actual = [evaluation_rank(n * copies, projected, k) for k in (first_degree - 1, first_degree)]
    assert (len(projected), 1 << (n * copies)) == counts and actual == ranks
    print(f"{name}, {copies} copies: {counts[0]}/{counts[1]} data words; "
          f"at degrees {first_degree - 1} and {first_degree}, ranks "
          f"{actual[0][0]}/{actual[0][1]} and {actual[1][0]}/{actual[1][1]}.")


if __name__ == "__main__":
    table = chain_table()
    check("Forced equality", [(1, -2, 3), (1, -2, -3)], 4, 4, (3840, 4096),
          [(299, 299), (793, 794)], table)
    check("Single NAE", [(1, 2, 3)], 2, 4, (60, 64),
          [(42, 42), (56, 57)], table)
