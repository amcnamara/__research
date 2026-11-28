"""Exact regional moment checks on a connected outerplanar NAE chain."""
from fractions import Fraction as Q


def affine_flats(n):
    """Generate affine flats by translating all linear spaces on a small cube."""
    spaces = {frozenset({0})}
    frontier = list(spaces)
    while frontier:
        space = frontier.pop()
        for v in range(1, 1 << n):
            if v in space:
                continue
            bigger = space | frozenset(x ^ v for x in space)
            if bigger not in spaces:
                spaces.add(bigger)
                frontier.append(bigger)
    for space in spaces:
        remaining = set(range(1 << n))
        while remaining:
            anchor = min(remaining)
            flat = {x ^ anchor for x in space}
            remaining -= flat
            yield flat


def solve_gram(matrix, rhs):
    rows = [list(map(Q, row)) + [Q(target)] for row, target in zip(matrix, rhs)]
    pivot_columns = []
    for col in range(len(rhs)):
        row = len(pivot_columns)
        pivot = next((i for i in range(row, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[row] = rows[row], rows[pivot]
        scale = rows[row][col]
        rows[row] = [entry / scale for entry in rows[row]]
        for i, other in enumerate(rows):
            if i != row:
                coef = other[col]
                rows[i] = [a - coef*b for a, b in zip(other, rows[row])]
        pivot_columns.append(col)
    assert not any(row[-1] for row in rows[len(pivot_columns):])
    solution = [Q(0)]*len(rhs)
    for i, col in enumerate(pivot_columns):
        solution[col] = rows[i][-1]
    return solution


def fillings(k, public, t):
    total = Q(0)
    for z in range(1 << k):
        # For a fixed pair of public bits, a clause fails exactly when all three agree.
        weight = Q(1)
        for i in range(k):
            left, right = public >> i & 1, public >> (i+1) & 1
            private = z >> i & 1
            if left == right == private:
                weight = 0
                break
            if left == private:
                weight *= t
        total += weight
    return total


def main():
    checked_flats = 0
    individual_counts = 0
    scored_menus = 0
    for k in range(1, 7):
        size = 1 << (k+1)
        wall_counts = [((b ^ (b >> 1)) & ((1 << k)-1)).bit_count() for b in range(size)]
        raw_counts = [2**d for d in wall_counts]
        periods = [delta for delta in range(size)
                   if all(raw_counts[b] == raw_counts[b ^ delta] for b in range(size))]
        assert periods == [0, size - 1]
        assert sum(n*n for n in raw_counts) == 2 * 5**k
        assert sum(fillings(k, b, Q(0))**2 for b in range(size)) == 2**(k+1)
        ts = [1+Q(j, k) for j in range(k+1)]
        counts = [[(1+t)**d for d in wall_counts] for t in ts]
        # Independent enumeration of the actual private spins at three weight choices.
        for b, d in enumerate(wall_counts):
            for t in (Q(0), Q(1), Q(4, 3)):
                assert fillings(k, b, t) == (1+t)**d
                individual_counts += 1
        means = [sum(values)/size for values in counts]
        gram = [[sum(a*b for a,b in zip(left,right))/size for right in counts] for left in counts]
        for width in sorted({1,k,k+1}):
            coeff = solve_gram([row[:width] for row in gram[:width]], means[:width])
            score = sum(c*m for c,m in zip(coeff,means))
            assert (score == 1) == (width == k+1)
            if width == 1:
                assert score == Q(9,10)**k
            for b in range(size):
                u = sum(c*v[b] for c,v in zip(coeff,counts))
                assert 2*u-u*u <= 1
            scored_menus += 1
        if k <= 3:
            for flat in affine_flats(k+1):
                codim = k+1-(len(flat).bit_length()-1)
                values = [2**wall_counts[b] for b in flat]
                ratio = Q(sum(values)**2, len(flat)*sum(v*v for v in values))
                assert ratio <= Q(9,10)**k * Q(40,9)**codim
                checked_flats += 1
    print("Private-filling evaluations, affine flats, exact Gram menus:",
          individual_counts, checked_flats, scored_menus)


if __name__ == "__main__":
    main()
