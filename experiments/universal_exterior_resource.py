"""Binary exterior-minor normal forms and literal coefficient compilation."""
from itertools import combinations, product
from random import Random

from paired_grassmann_weights import rank


def toggle(terms, value):
    if value in terms:
        terms.remove(value)
    else:
        terms.add(value)


def wedge_column(terms, column):
    result = set()
    for term in terms:
        available = column & ~term
        while available:
            unit = available & -available
            toggle(result, term | unit)
            available ^= unit
    return result


def contract(terms, covector):
    result = set()
    for term in terms:
        bits = term & covector
        while bits:
            unit = bits & -bits
            toggle(result, term ^ unit)
            bits ^= unit
    return result


def simple(terms, dim, degree):
    """The rank of the one-slot flattening equals the support dimension."""
    columns = [sum(1 << a for a in contract(terms, 1 << i)) for i in range(dim)]
    return rank(columns) == degree


def bell_minor(terms, dim):
    leader = min(terms)
    chosen = [i for i in range(dim) if leader >> i & 1]
    outside = [i for i in range(dim) if not leader >> i & 1]
    changes = [(i, a) for i in chosen for a in outside
               if (leader ^ (1 << i) ^ (1 << a)) in terms]
    chart = terms.copy()
    for i, a in changes:
        extra = {(m ^ (1 << i)) | (1 << a) for m in chart
                 if (m >> i & 1) and not (m >> a & 1)}
        chart ^= extra
    if chart == {leader}:
        return False
    witness = min(chart - {leader}, key=lambda m: (m & ~leader).bit_count())
    assert (witness & ~leader).bit_count() >= 2
    for i in chosen:
        if witness >> i & 1:
            chart = contract(chart, 1 << i)
    chart = {m for m in chart if not m & ~(leader | witness)}
    left = [1 << i for i in chosen if not witness >> i & 1]
    right = [1 << i for i in outside if witness >> i & 1]
    for a, b in zip(left[2:], right[2:]):
        chart = contract(chart, a | b)
    assert chart == {sum(left[:2]), sum(right[:2])}
    return True


def check_normal():
    rng = Random(17723)
    total = 0
    for dim, degree in [(5, 3), (6, 2), (7, 3), (7, 4), (8, 5)]:
        masks = [sum(1 << i for i in v) for v in combinations(range(dim), degree)]
        samples = (range(1, 1 << len(masks)) if dim == 5 else
                   [rng.getrandbits(len(masks)) for _ in range(160)])
        for s in samples:
            terms = {m for i, m in enumerate(masks) if s >> i & 1}
            if terms:
                assert bell_minor(terms, dim) != simple(terms, dim, degree)
                total += 1
        for _ in range(30):
            terms = {0}
            for _ in range(degree):
                terms = wedge_column(terms, rng.randrange(1 << dim))
            if terms:
                assert not bell_minor(terms, dim) and simple(terms, dim, degree)
                total += 1
    return total


def compiled(clauses, variable_count):
    occurrences = [[] for _ in range(variable_count)]
    columns, rows = [], []
    offset = 2 * variable_count
    for clause in clauses:
        if not clause:
            return set()
        for i, signed in enumerate(clause):
            true = 1 << (offset + i)
            false = true ^ (1 << (offset + (i + 1) % len(clause)))
            occurrences[abs(signed)-1].append(len(columns))
            columns.append([false,true] if signed > 0 else [true,false])
            rows.append(true)
        offset += len(clause)
    wires = [None] * len(columns)
    for i, ids in enumerate(occurrences):
        path = [1 << (2*i)]
        for _ in ids[1:]:
            path.append(1 << offset)
            rows.append(1 << offset)
            offset += 1
        path.append(1 << (2*i+1))
        for j, occurrence in enumerate(ids):
            wires[occurrence] = path[j:j+2]
    result = {0}
    for choices, labels in zip(columns, wires):
        result = (wedge_column(wedge_column(result, choices[0]), labels[0]) ^
                  wedge_column(wedge_column(result, choices[1]), labels[1]))
    for row in rows:
        result = contract(result, row)
    for i, ids in enumerate(occurrences):
        if not ids:
            result = wedge_column(result, 3 << (2*i))
    return result


def check_compile():
    rng = Random(327)
    formulae = [([], 3), ([[]], 3), ([[1,1],[-1]], 1), ([[1,-1]], 2)]
    for _ in range(96):
        n = rng.randrange(1,5)
        clauses = [[rng.choice((-1,1)) * rng.randrange(1,n+1)
                    for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))]
        formulae.append((clauses,n))
    for clauses,n in formulae:
        actual = compiled(clauses,n)
        expected = {sum(1 << (2*i+b) for i,b in enumerate(word))
                    for word in product(range(2), repeat=n)
                    if all(any(word[abs(lit)-1] == (lit > 0) for lit in c) for c in clauses)}
        assert actual == expected
        for i in reversed(range(n)):
            actual = contract(actual, 3 << (2*i))
        assert (0 in actual) == (len(expected) % 2)
    return len(formulae)


if __name__ == '__main__':
    print(f'{check_normal()} normal forms and {check_compile()} full exterior compilations')
