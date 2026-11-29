"""Exact draws with weights that are products of independently tossable coins."""

from fractions import Fraction
from math import prod


def balanced_order(ratios):
    """Keep partial log ratios near their straight-line interpolation exactly."""
    length = len(ratios)
    if length < 2:
        return list(range(length))
    total = prod(ratios)
    low, high, equal = [], [], []
    for index, ratio in enumerate(ratios):
        power = ratio ** length
        if power < total:
            low.append(index)
        elif power > total:
            high.append(index)
        else:
            equal.append(index)

    # debit is the Lth power of the product of centered prefix ratios.
    order = []
    debit = Fraction(1)
    while low or high:
        if low and (debit >= 1 or not high):
            index = low.pop()
        else:
            index = high.pop()
        order.append(index)
        debit *= ratios[index] ** length / total
    return order + equal


def pilot_order(left, right, rng):
    """Independent pilots affect the running time alone. Each coin accepts rng."""
    length = len(left)
    if length <= 6:
        return list(range(length))
    trials = length ** 4
    ratios = []
    for first, second in zip(left, right, strict=True):
        a = 1 + sum(first(rng) for _ in range(trials))
        b = 1 + sum(second(rng) for _ in range(trials))
        ratios.append(Fraction(a, b))
    return balanced_order(ratios)


def race(left, right, rng):
    """Return True with probability p/(p+q) using the two given coins."""
    while True:
        choose_left = bool(rng.getrandbits(1))
        if (left if choose_left else right)(rng):
            return choose_left


def product_contest(left, right, rng, order=None):
    """Return True with odds prod(left)/prod(right); all coins are positive."""
    length = len(left)
    if length != len(right):
        raise ValueError("product lengths differ")
    if not length:
        return bool(rng.getrandbits(1))
    if order is None:
        order = pilot_order(left, right, rng)
    elif sorted(order) != list(range(length)):
        raise ValueError("the walk needs a permutation of all factors")
    position = 0
    while -length < position < length:
        index = order[position % length]
        if race(left[index], right[index], rng):
            position += 1
        else:
            position -= 1
    return position == length


class ProductMenu:
    """Positive equal-length rows of coin callables; return a weighted row index."""

    def __init__(self, rows):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or len({len(row) for row in self.rows}) != 1:
            raise ValueError("need a nonempty rectangular menu")
        self.orders = {}

    def _first_wins(self, a, b, rng):
        if (a, b) not in self.orders:
            self.orders[a, b] = pilot_order(self.rows[a], self.rows[b], rng)
        return product_contest(self.rows[a], self.rows[b], rng, self.orders[a, b])

    def draw(self, rng):
        size = len(self.rows)
        if size == 1:
            return 0
        if not self.rows[0]:
            return rng.randrange(size)
        images = list(range(size))
        while True:
            a, b = sorted(rng.sample(range(size), 2))
            first_wins = self._first_wins(a, b, rng)
            # Prepend the earlier map. Its two changed inputs have the same image.
            winner = a if first_wins else b
            images[a] = images[b] = images[winner]
            if all(value == images[0] for value in images):
                return images[0]
