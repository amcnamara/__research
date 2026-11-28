"""Exact conditioning control using nontrivial Walsh characters as the old sites."""

from fractions import Fraction
from itertools import combinations


LATENT_COUNT = 64
SITES = tuple(range(1, LATENT_COUNT))


def sign(character, point):
    return (-1) ** ((character & point).bit_count())


def test_forest():
    triples = ((0, 1, 2), (2, 3, 4), (4, 5, 6), (4, 7, 8), (8, 9, 10))
    n = 11
    words = [tuple(1 if mask & (1 << i) else -1 for i in range(n))
             for mask in range(1 << n)]
    words = [x for x in words if all(x[i] * x[j] * x[k] == 1 for i, j, k in triples)]
    assert len(words) == 64
    functions = [(i,) for i in range(n)] + [edge[:2] for edge in triples]
    count = zeros = 0
    for first, second in combinations(functions, 2):
        closure = set(first + second)
        while True:
            enlarged = closure.union(*(set(edge) for edge in triples
                                       if len(closure.intersection(edge)) >= 2))
            if enlarged == closure:
                break
            closure = enlarged
        boundary = closure.union(*(set(edge) for edge in triples if closure.intersection(edge)))
        by_answers = {}
        for x in words:
            tag = tuple(all(x[i] > 0 for i in pin) for pin in (first, second))
            by_answers.setdefault(tag, []).append(x)
        for branch in by_answers.values():
            count += 1
            for i, j in combinations(range(n), 2):
                if i not in boundary or j not in boundary:
                    assert sum(x[i] * x[j] for x in branch) == 0
                    zeros += 1
    for outcome in (-1, 1):
        branch = [x for x in words if x[0] == outcome]
        correlations = {(i, j): sum(x[i] * x[j] for x in branch)
                        for i, j in combinations(range(n), 2)}
        assert {ij: v for ij, v in correlations.items() if v} == {(1, 2): outcome * 32}
    print(f"Five-clause forest: {count} positive two-pin branches and {zeros} exact "
          "orthogonality checks, including a correlated boundary pair.")


def run():
    points = tuple(range(LATENT_COUNT))
    # The unconditioned site Gram is I. The dual Gram of any b selected
    # latent rows is 64 I_b - J_b before normalizing the conditional law.
    for i in SITES:
        for j in SITES:
            assert sum(sign(i ^ j, x) for x in points) == LATENT_COUNT * (i == j)
    assert all(sum(sign(i, x) * sign(i, y) for i in SITES) == -1
               for x, y in combinations(points, 2))
    assert len(SITES) == LATENT_COUNT - 1

    checked = 0
    empty = 0

    def visit(branch, depth, used, bits):
        nonlocal checked, empty
        if not branch:
            empty += 1
            return
        count = len(branch)
        prob = Fraction(count, LATENT_COUNT)
        assert (prob * (2 ** len(used))).denominator == 1
        assert prob >= Fraction(1, 4**depth)
        # These are exact nonzero eigenvalues of the *unweighted* Gram,
        # with a trailing zero when the full latent support is used.
        spectrum = [Fraction(LATENT_COUNT, count)] * (count - 1)
        spectrum.append(Fraction(LATENT_COUNT - count, count))
        assert max(spectrum) <= 1 / prob
        assert sum(spectrum) == len(SITES)
        for r in (1, 3, 5):
            tail = sum(spectrum[r:]) / len(SITES)
            assert tail >= 1 - Fraction(r * 4**depth, len(SITES))
        if bits == (True,):
            assert prob == Fraction(1, 4) and max(spectrum) == 4
        checked += 1
        if depth == 4:
            return
        # Distinct character choices depend on the earlier outcomes. A
        # repeated sign can make one branch impossible.
        if depth == 0:
            pair = (1, 2)
        elif depth == 1:
            pair = (4, 8) if bits[-1] else (1, 1)
        elif depth == 2:
            pair = (3, 16) if bits[-1] else (8, 32)
        else:
            pair = (1, 2) if bits[0] else (9, 23)
        for answer in (False, True):
            subset = tuple(x for x in branch
                           if (sign(pair[0], x) > 0 and sign(pair[1], x) > 0) == answer)
            visit(subset, depth + 1, used.union(pair), bits + (answer,))

    visit(points, 0, set(), ())
    assert empty > 0
    print(f"63 orthogonal old signs, {checked} positive adaptive nodes, {empty} impossible "
          "nodes, and a sharp norm-four one-pin branch.")


if __name__ == "__main__":
    run()
    test_forest()
