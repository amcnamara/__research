"""Five-step normal-space bounds for consecutive not-all-equal triples over every field."""

from fractions import Fraction
from functools import lru_cache


def prime_divisors(value):
    value = abs(value)
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            yield divisor
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        yield value


def normal_space_certificate(characteristic=0):
    """Compute the two pinned and one terminal table over Q or a prime field.

    The rational run records every prime dividing a chosen elimination pivot's
    numerator or denominator. At all other primes the same row operations
    specialize and all ranks and dimension tests used below agree.
    """
    exceptional = set()

    def reduce(value):
        return value % characteristic if characteristic else Fraction(value)

    def rref(rows):
        matrix = [list(map(reduce, row)) for row in rows]
        rank = 0
        for column in range(4):
            pivot = next((i for i in range(rank, len(matrix)) if matrix[i][column]), None)
            if pivot is None:
                continue
            matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
            value = matrix[rank][column]
            if characteristic:
                inverse = pow(value, -1, characteristic)
            else:
                exceptional.update(prime_divisors(value.numerator))
                exceptional.update(prime_divisors(value.denominator))
                inverse = 1 / value
            basis_row = [reduce(x * inverse) for x in matrix[rank]]
            matrix[rank] = basis_row
            for i, row in enumerate(matrix):
                if i != rank and row[column]:
                    matrix[i] = [reduce(x - row[column] * y) for x, y in zip(row, basis_row)]
            rank += 1
        return tuple(tuple(row) for row in matrix[:rank])

    def transpose_zero(row):
        a, _, c, _ = row
        return (0, c, a, c)

    def transpose_one(row):
        _, b, _, d = row
        return (b, d, b, 0)

    def pure_images(space, order, transpose):
        # Put the two prohibited coordinates first. The basis rows vanishing
        # in both positions span the whole intersection with the pure plane.
        permuted = rref(tuple(row[i] for i in order) for row in space)
        inverse = tuple(order.index(i) for i in range(4))
        return [transpose(tuple(row[i] for i in inverse)) for row in permuted if row[:2] == (0, 0)]

    @lru_cache(None)
    def predecessors(space):
        zero = rref(map(transpose_zero, space))
        one = rref(map(transpose_one, space))
        joint = rref(zero + one)
        pure = rref(pure_images(space, (1, 3, 0, 2), transpose_zero)
                    + pure_images(space, (0, 2, 1, 3), transpose_one))
        terms = [(joint, 0)]
        if len(zero) < 2:
            terms.append((zero, 1))
        if len(one) < 2:
            terms.append((one, 1))
        if len(pure) < len(space):
            terms.append((pure, 1))
        return terms

    @lru_cache(None)
    def polynomial(space, depth):
        if len(space) == 4:
            return ()
        if not depth or not space:
            return (1,)
        result = [0] * (depth + 1)
        for child, shift in predecessors(space):
            for power, count in enumerate(polynomial(child, depth - 1)):
                result[power + shift] += count
        return tuple(result)

    def table(rows, depth):
        space = rref(rows)
        return tuple(polynomial(space, d) for d in range(1, depth + 1))

    pinned_zero = table(((0, 0, 1, 0), (0, 1, 0, 1)), 5)
    pinned_one = table(((1, 0, 1, 0), (0, 1, 0, 0)), 5)
    terminal = table(((1, 1, 1, 1),), 2)
    return (pinned_zero, pinned_one, terminal), tuple(sorted(exceptional))


if __name__ == "__main__":
    tables, primes = normal_space_certificate()
    pinned = ((1, 2), (1, 4, 5), (0, 5, 16, 8), (0, 4, 25, 36, 13),
              (0, 0, 27, 85, 76, 21))
    terminal = ((1, 3), (0, 4, 6))
    assert tables == (pinned, pinned, terminal)
    assert primes == ()  # Every rational pivot encountered has value 1 or -1.
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        assert normal_space_certificate(p)[0] == tables
    # At K >= 3, bound the positive coefficients after stripping the leading
    # factor of K^-2 or K^-1, respectively.
    assert sum(Fraction(c, 3**i) for i, c in enumerate(pinned[-1][2:])) <= 65
    assert sum(Fraction(c, 3**i) for i, c in enumerate(terminal[-1][1:])) == 6
    print("Pinned coefficients by depth", pinned)
    print("Terminal coefficients by depth", terminal)
    print("No exceptional primes; eight modular replays agree.")
