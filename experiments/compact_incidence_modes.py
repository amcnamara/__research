"""Exact checks for compact-incidence-modes.md, using only the standard library."""
from fractions import Fraction
from itertools import combinations, product


def rref(rows, columns):
    a = [list(map(Fraction, row)) for row in rows]
    pivot = []
    for j in range(columns):
        rank = len(pivot)
        pos = next((i for i in range(rank, len(a)) if a[i][j]), None)
        if pos is None:
            continue
        a[rank], a[pos] = a[pos], a[rank]
        scale = a[rank][j]
        a[rank] = [v/scale for v in a[rank]]
        for i, row in enumerate(a):
            if i != rank and row[j]:
                c = row[j]
                a[i] = [x-c*y for x, y in zip(row, a[rank])]
        pivot.append(j)
    return a, pivot


def rationally_rejected(rows, n, pins):
    matrix = [list(row) for row in rows]
    for col, value in pins:
        matrix.append([int(j == col) for j in range(n)] + [value])
    a, piv = rref(matrix, n)
    if any(row[-1] for row in a[len(piv):]):
        return True
    free = sorted(set(range(n)) - set(piv))
    return any(all(row[j] == 0 for j in free) and row[-1] not in (0, 1)
               for row in a[:len(piv)])


def binary_filter(rows, n, pins=()):
    # Unit clauses have a repeated literal. The nullary test handles constants.
    if rationally_rejected(rows, n, pins):
        return False
    adj = [set([i]) for i in range(2*n)]
    for arity in (1, 2):
        for cols in combinations(range(n), arity):
            for word in product(range(2), repeat=arity):
                extra = tuple(zip(cols, word))
                if rationally_rejected(rows, n, pins + extra):
                    i = 2*cols[0] + word[0]
                    j = 2*cols[-1] + word[-1]
                    adj[i].add(j^1)
                    adj[j].add(i^1)
    for k in range(2*n):
        for i in range(2*n):
            if k in adj[i]:
                adj[i] |= adj[k]
    return all(not (i^1 in adj[i] and i in adj[i^1]) for i in range(2*n))


def exhaustive_binary_check():
    count = 0
    # z and w depend on overlapping pairs of three physical free bits.
    for p, q in product(((-1, 1, 1), (0, 1, 1), (1, -1, -1),
                         (Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2))), repeat=2):
        rows = [[-p[1], -p[2], 0, 1, 0, p[0]], [0, -q[1], -q[2], 0, 1, q[0]]]
        solutions = [w for w in product(range(2), repeat=5)
                     if all(sum(a*b for a, b in zip(row,w)) == row[-1] for row in rows)]
        for pins in ((), ((3, 0),), ((3, 1),), ((4, 1),), ((3, 0), (4, 1))):
            ok = any(all(w[j] == b for j,b in pins) for w in solutions)
            assert binary_filter(rows, 5, pins) == ok
            count += 1
    return count


def prism(n):
    return [{i, (i-1) % n, (i+1) % n} for i in range(n)]


def edge_sum(a, n, i, j, k, ell):
    base = len(a)
    out = [r.copy() for r in a] + [{v+base for v in row} for row in prism(n)]
    out[i].remove(j)
    out[base+k].remove(base+ell)
    out[i].add(base+ell)
    out[base+k].add(j)
    return out


def boolean_covers(rows):
    n = len(rows)
    masks = [sum(1 << i for i, row in enumerate(rows) if j in row) for j in range(n)]
    def visit(covered, chosen):
        if covered == (1 << n)-1:
            yield tuple(sorted(chosen))
            return
        first = ((~covered) & (covered+1)).bit_length()-1
        for j in rows[first]:
            if not masks[j] & covered:
                yield from visit(covered | masks[j], chosen + (j,))
    return list(visit(0, ()))


def cubic_box():
    a = prism(4)
    for stage in ((6,3,3,5,0), (6,2,3,4,5), (8,14,13,4,5)):
        a = edge_sum(a,*stage)
    assert all(len(row)==3 for row in a)
    assert all(sum(j in row for row in a)==3 for j in range(24))
    sols = sorted(boolean_covers(a))
    assert sols == [(0, 5, 8, 12, 15, 16, 19, 21), (0, 6, 9, 12, 15, 16, 19, 21)]
    # x replaces local coordinate 5 in row 6. Local coordinates y=5, t=23 are free.
    other = [j for j in range(24) if j not in (5,23)]
    aug = [[int(j in row) for j in other] +
           [1,-int(i==6),-int(5 in row and i!=6),-int(23 in row)] for i,row in enumerate(a)]
    reduced, piv = rref(aug, len(other))
    assert len(piv)==22 and all(not any(row) for row in reduced[22:])
    coeff={j:tuple(row[22:]) for j,row in zip(other,reduced)}
    coeff[5]=(0,0,1,0)
    coeff[23]=(0,0,0,1)
    for i,row in enumerate(a):
        expressions=[(0,1,0,0) if (i,j)==(6,5) else coeff[j] for j in row]
        assert tuple(map(sum,zip(*expressions))) == (1,0,0,0)
    assert max(abs(c) for row in coeff.values() for c in row)==2
    return [sum(row[h]!=0 for row in coeff.values()) for h in (1,2,3)]


def triangle():
    tested = 0
    for x,y,z in product(range(2),repeat=3):
        real=(Fraction(1-x+y-z,2), Fraction(1-x-y+z,2), Fraction(1+x-y-z,2), 1-x-y)
        legal=[(a,b,c,s) for a,b,c,s in product(range(2),repeat=4)
               if (x+a+b,y+b+c,z+c+a,x+y+s)==(1,1,1,1)]
        assert legal == ([real] if x+y+z==1 else [])
        tested += 1
    return tested


def gram_completion():
    n = 5
    clauses = list(combinations(range(n), 3))
    count = 0
    for selected in combinations(clauses[:8], 3):
        weights = (1, 2, 4)
        G = [[sum(w for row,w in zip(selected, weights) if i in row and j in row)
              for j in range(n)] for i in range(n)]
        b = [-G[i][i] for i in range(n)]
        c = sum(weights)
        r = Fraction(1,3)
        for i in range(n):
            inferred = (b[i] + 2*r*sum(G[i][j] for j in range(n) if j != i))/(1-2*r)
            assert inferred == G[i][i]
        assert c == r*r*sum(map(sum,G))
        for word in product(range(2), repeat=n):
            value = sum(w*(sum(word[i] for i in row)-1)**2 for row,w in zip(selected, weights))
            assert value == c + sum(x*y for x,y in zip(b,word)) + sum(
                2*G[i][j]*word[i]*word[j] for i,j in combinations(range(n),2))
            assert (value == 0) == all(sum(G[i][j]*(word[j]-r) for j in range(n)) == 0
                                      for i in range(n))
        count += 1
    return count


if __name__ == "__main__":
    print("Hidden two-mode tests with extra physical pins:",exhaustive_binary_check())
    print("Exact planar ternary-port table entries:",triangle())
    print("Weighted quadratic Gram reconstructions:",gram_completion())
    print("Cubic box mode supports (x, y, t):",cubic_box())
