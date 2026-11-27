"""Exact support spans, close-pair holdout gaps, and completions of partial pins."""

from fractions import Fraction
from itertools import combinations, product


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return pivots


def outside(word, pivots):
    while word and word.bit_length()-1 in pivots:
        word ^= pivots[word.bit_length()-1]
    return bool(word)


def support_checks():
    spans = 0
    for degree in (1, 2, 3):
        n = 2*degree + 1
        words = range(1 << n)
        monomials = [x for x in words if x.bit_count() <= degree]
        for side in (0, 1):
            features = [sum(int(x&m == m) << i for i, m in enumerate(monomials))
                        for x in words if (x.bit_count() > degree) == side]
            assert len(basis(features)) == len(monomials)
            spans += 1
    holds = 0
    for mask in range(1, 8):
        p = [x for x in range(8) if (x&mask).bit_count() % 2 == 0]
        q = [x for x in range(8) if x not in p]
        for rows in product(p, repeat=3):
            space = basis(rows)
            p_tail = Fraction(sum(outside(x, space) for x in p), len(p))
            q_tail = Fraction(sum(outside(x, space) for x in q), len(q))
            # Mixture (7P+Q)/8 has total variation 1/8 from P.
            close_tail = (7*p_tail + q_tail)/8
            assert q_tail == 1 and close_tail-p_tail <= Fraction(1, 8)
            if len(space) == 2:
                assert p_tail == 0 and close_tail == Fraction(1, 8)
            holds += 1
    return spans, holds


def loss(word, clauses):
    return sum((word & scope) == forbidden for scope, forbidden in clauses)


def completion_checks():
    checks = 0
    n = 4
    scopes = [sum(1 << j for j in sites) for sites in combinations(range(n), 3)]
    for witness in range(1 << n):
        clauses = []
        for j, scope in enumerate(scopes):
            for flip in range(1, 1 << n):
                if flip & ~scope == 0 and (j + flip) % 3 == 0:
                    clauses.append((scope, (witness ^ flip) & scope))
        assert loss(witness, clauses) == 0
        for pinned in range(1 << n):
            short = [(scope, forbid) for scope, forbid in clauses if scope & pinned]
            missed = len(clauses) - len(short)
            completions = [word for word in range(1 << n)
                           if (word ^ witness) & pinned == 0 and loss(word, short) == 0]
            assert witness in completions
            assert all(loss(word, clauses) <= missed for word in completions)
            checks += len(completions)
    return checks


if __name__ == "__main__":
    print("Majority spans, holdout probabilities, partial-pin completions:",
          *support_checks(), completion_checks())
