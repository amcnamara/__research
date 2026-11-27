"""Exact four-atom block laws and their common source-coordinate Gram vectors."""

from collections import Counter
from itertools import combinations, product

from contextual_plane_relaxation import BITS3, nae_failure, nae_pair, split_clauses


# Absolute literal values are one-based variable indices. All scopes are distinct.
PIN = ((-1, 5, -8), (2, -4, 6), (-2, -4, -8), (-2, -7, 8), (3, 5, 8),
       (-3, -6, 8), (-4, -5, -7), (4, 5, -8), (4, -6, -7), (4, 6, 8),
       (-5, -6, 7), (-5, 6, -8), (6, 7, 8))
MISSING_CLAUSE = (1, 2, 5)


def literal_bits(clause, source):
    return tuple(source[abs(lit)] ^ (lit < 0) for lit in clause)


def check_pin():
    clauses = (MISSING_CLAUSE, *PIN)
    assert len({tuple(sorted(map(abs, row))) for row in clauses}) == len(clauses)
    words = [dict(enumerate(word, 1)) for word in product((0, 1), repeat=8)]
    failed = [tuple(i for i, row in enumerate(clauses) if not any(literal_bits(row, word)))
              for word in words]
    assert all(failed) and all((i,) in failed for i in range(len(clauses)))
    models = [word for word, bad in zip(words, failed) if bad == (0,)]
    assert len(models) == 4 and all(not any(literal_bits(MISSING_CLAUSE, w)) for w in models)
    assert not any(all(sum(literal_bits(row, w)) % 2 for row in PIN) for w in words)
    print("256 source words, 4 models of the 13-clause pin, and 14 minimality witnesses checked")


def atom(literals):
    # All square bits, clause references and synchronization auxiliaries are zero.
    private = [0] * 9
    triples = []
    for context in range(6):
        for forbidden in BITS3:
            if sum(forbidden) % 2 == (context == 5):
                continue
            six = (*literals, *forbidden)  # truth values of the forbidden-row disjunction at zero
            prefix = tuple(int(not any(six[:stop])) for stop in (2, 3, 4))
            private.extend(prefix)
            for clause in split_clauses(six, prefix):
                helper = int(not any(clause[:2]))
                private.extend((helper, 0))
                triples.extend(nae_pair(clause, helper))
    assert len(private) == 273 and len(triples) == 192
    assert not any(map(nae_failure, triples))
    return private, triples


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def check_gluing():
    blocks = []
    pair_checks = 0
    for clause in PIN:
        scope = tuple(map(abs, clause))
        sources = [dict(zip(scope, word)) for word in BITS3]
        sources = [s for s in sources if sum(literal_bits(clause, s)) % 2]
        assert len(sources) == 4
        blocks.append((set(scope), sources))
        atoms = [atom(literal_bits(clause, s)) for s in sources]
        basis = [(1,)*4] + [tuple(1-2*s[i] for s in sources) for i in scope]
        assert all(dot(x, y) == 4 * (i == j) for i, x in enumerate(basis)
                   for j, y in enumerate(basis))

        def global_vector(profile):
            # Coefficients scaled by four in the one shared constant + eight source directions.
            vector = [0]*9
            for i, orthogonal in zip((0, *scope), basis):
                vector[i] = dot(profile, orthogonal)
            return vector

        for i in range(273):
            profile = tuple(1-2*private[i] for private, _ in atoms)
            vector = global_vector(profile)
            for j in range(4):
                assert sum(vector[i] * col[j] for i, col in zip((0, *scope), basis)) == 4*profile[j]
        for index in range(192):
            rows = [triples[index] for _, triples in atoms]
            profiles = [basis[0], *(tuple(1-2*row[j] for row in rows) for j in range(3))]
            vectors = [global_vector(col) for col in profiles]
            for i, j in product(range(4), repeat=2):
                assert dot(vectors[i], vectors[j]) == 4*dot(profiles[i], profiles[j])
                pair_checks += 1
    shared = Counter()
    for (first, left), (second, right) in combinations(blocks, 2):
        overlap = sorted(first & second)
        counts = [Counter(tuple(s[i] for i in overlap) for s in sources) for sources in (left, right)]
        assert counts[0] == counts[1] and len(counts[0]) == 2**len(overlap)
        assert set(counts[0].values()) == {4//2**len(overlap)}
        shared[len(overlap)] += 1
    assert set(shared) == {0, 1, 2}
    print(f"{4*len(blocks)} block atoms, {pair_checks} Gram entries, overlap checks {dict(sorted(shared.items()))}")


if __name__ == "__main__":
    check_pin()
    check_gluing()
