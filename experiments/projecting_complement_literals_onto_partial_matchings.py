"""Exact binary controls for the comparison with Riis Lemma 14.1.

No proof-system extension is used in the rectangle checks. The last check
explicitly allows extension names and tests its cubic local calculation.
"""
from itertools import combinations, permutations
from math import comb
from operator import xor
from functools import reduce


def bits(w):
    while w:
        yield w & -w
        w &= w - 1


def board(r, m):
    rows = [((1 << m)-1) << (i*m) for i in range(r)]
    cols = [sum(1 << (i*m+j) for i in range(r)) for j in range(m)]
    through = {1 << (i*m+j): rows[i] | cols[j] for i in range(r) for j in range(m)}
    return rows + cols, through


def matchings(r, m, d):
    for k in range(d+1):
        for left in combinations(range(r), k):
            for right in permutations(range(m), k):
                yield sum(1 << (i*m+j) for i, j in zip(left, right))


def closure(r, m, d):
    """All linear combinations, remultiplying whenever the reduced degree allows.

    Passing proves no final 1 even in the calculus on matchings that
    normalizes products for free whenever their parent has degree below d.
    """
    sides, incident = board(r, m)
    basis = list(matchings(r, m, d))
    index = {w: j for j, w in enumerate(basis)}
    first_top = next(j for j, w in enumerate(basis) if w.bit_count() == d)
    echelon, work = {}, []

    def add(row):
        while row:
            j = row.bit_length()-1
            if j not in echelon:
                echelon[j] = row
                if j < first_top:
                    work.append(row)
                return
            row ^= echelon[j]

    for s in sides:
        add(1 | sum(1 << index[e] for e in bits(s)))
    while work and 0 not in echelon:
        row = work.pop()
        for e, neighborhood in incident.items():
            x = 0
            for bit in bits(row):
                w = basis[bit.bit_length()-1]
                if not (w & (neighborhood ^ e)):
                    x ^= 1 << index[w | e]
            add(x)
    return len(basis), len(echelon), 0 in echelon


def all_literals():
    """Positive and negative supports need not be disjoint. Also test repeats."""
    sides, incident = board(2, 3)
    small = list(matchings(2, 3, 2))
    # Truth vectors on ALL partial matchings distinguish normal polynomials.
    values = {w: sum(1 << i for i, x in enumerate(small) if x & w == w)
              for w in small}

    def times(row, e, bar):
        # GF(2) sum, including collisions and repeated edge variables.
        out = row.copy() if bar else set()
        for w in row:
            if not w & (incident[e] ^ e):
                out ^= {w | e}
        return out

    def project(u, v):
        row = {0}
        for edge in bits(u):
            row = times(row, edge, False)
        for edge in bits(v):
            row = times(row, edge, True)
        return row

    steps = 0
    for a in range(64):
        for b in range(64):
            row = project(a, b)
            assert reduce(xor, (values[w] for w in row), 0) == sum(
                1 << i for i, x in enumerate(small) if x & a == a and not x & b)
            for e in incident:
                assert times(row, e, False) == project(a | e, b)
                assert times(row, e, True) == project(a, b | e)
                steps += 2
    # Start with one more row and column. Force each cell in turn.
    for fixed in range(12):
        outside, cross = board(3, 4)
        selected = 1 << fixed
        kept = {i: 1 << j for j, i in enumerate(bits(4095 ^ cross[selected]))}
        for s in outside:
            projected = {0}
            for e in bits(s):
                if e != selected and e not in kept or selected & (s ^ e):
                    continue
                mapped = project(kept.get(e, 0), sum(kept.get(t, 0) for t in bits(s ^ e)))
                projected ^= mapped
            assert projected == (set() if selected & s else {0} | set(bits(
                sum(kept.get(t, 0) for t in bits(s)))))
    return len(small), steps, 12 * 7


def support_control():
    # Rook polynomial count for the monomial consisting of r negated
    # diagonal entries. Surviving support alone does not count positives.
    r, m = 6, 8
    k = 2
    records = {}
    for domain in combinations(range(r), k):
        for image in permutations(range(m), k):
            if any(i == j for i, j in zip(domain, image)):
                continue
            live = r - len(set(domain) | set(image))
            records[live] = records.get(live, 0) + 1
    return comb(r, k)*m*(m-1), sorted(records.items())


def gate_laws(n):
    """Raw PC spans over F2 with a name for each nonempty squarefree product."""
    names = list(range(1, 1 << n))
    equations = []
    for a in names:
        equations.append({(a, a), (a,)})
        b = 1 << (a.bit_length()-1)
        if b != a:
            equations.append({(a ^ b, b), (a,)})
    system = {}

    def reduce_row(row):
        while row:
            pivot = max(row, key=lambda term: (len(term), term))
            if pivot not in system:
                return row, pivot
            row ^= system[pivot]
        return row, None

    def insert(row):
        row, pivot = reduce_row(row)
        if row:
            system[pivot] = row

    pending = list(equations)
    seen = set()
    # Derive dynamic closure at formal degree three. Every new pivot
    # below three is multiplied again, including derived product identities.
    while pending:
        row, pivot = reduce_row(pending.pop())
        if not row:
            continue
        insert(row)
        if len(pivot) < 3:
            assert pivot not in seen
            seen.add(pivot)
            for i in names:
                pending.append({tuple(sorted(t + (i,))) for t in row})
    for a in names:
        for b in names:
            assert not reduce_row({tuple(sorted((a, b))), (a | b,)})[0]
    return len(names), len(system), len(names)**2


if __name__ == "__main__":
    print("partial matchings, literal steps, vertex projections", *all_literals())
    print("negative diagonal surviving supports", support_control())
    for r, m, d, answer in [(4, 6, 1, False), (4, 6, 2, True),
                            (4, 8, 2, False), (6, 10, 3, False)]:
        size, rank, refutes = closure(r, m, d)
        assert refutes == answer
        print("rectangle", r, m, "cap", d, "basis", size, "rank", rank, "one", refutes)
    for n in range(2, 5):
        print("fresh names including inputs, rank, ordered pairs", *gate_laws(n))
