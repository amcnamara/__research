"""Exact product-weight comparisons using a quadratic expected number of input tosses."""

from fractions import Fraction

from exact_selection_from_products_of_local_coins import ProductMenu


def stream_order(left_costs, right_costs):
    """Interleave the negative left and positive right log odds in their fixed orders."""
    length = len(left_costs)
    if length != len(right_costs) or any(x < 0 for xs in (left_costs, right_costs) for x in xs):
        raise ValueError("the two cost lists must have equal length and nonnegative entries")
    left = right = 0
    total = 0
    order = []
    while left < length and right < length:
        if total >= 0:
            order.append(left)
            total -= left_costs[left]
            left += 1
        else:
            order.append(length + right)
            total += right_costs[right]
            right += 1
    order.extend(range(left, length))
    order.extend(range(length + right, 2*length))
    return order


def _pilot_cost(coin, repetitions, rng):
    # E[H_failures] = -log(p). The common divisor 'repetitions' cancels in the merge.
    total = Fraction(0)
    for _ in range(repetitions):
        failures = 0
        while not coin(rng):
            failures += 1
            total += Fraction(1, failures)
    return total


def pilot_stream_order(left, right, rng):
    if len(left) != len(right):
        raise ValueError("product lengths differ")
    length = len(left)
    return stream_order([_pilot_cost(coin, length, rng) for coin in left],
                        [_pilot_cost(coin, length, rng) for coin in right])


def contest_with_order(left, right, order, rng, *, deadline=None):
    """Return the winner, or None if the public attempt deadline expires."""
    length = len(left)
    period = 2*length
    if length != len(right) or sorted(order) != list(range(period)):
        raise ValueError("expected equally long products and a permutation of both streams")
    if deadline is not None and (type(deadline) is not int or deadline < 0):
        raise ValueError("deadline must be a nonnegative integer")
    if not period:
        return bool(rng.getrandbits(1))
    position = attempts = 0
    while deadline is None or attempts < deadline:
        label = order[position % period]
        step_right = rng.getrandbits(1)
        attempts += 1
        if step_right:
            if label >= length or left[label](rng):
                position += 1
        elif label < length or right[label-length](rng):
            position -= 1
        if abs(position) == period:
            return position > 0
    return None


def quadratic_product_contest(left, right, rng):
    order = pilot_stream_order(left, right, rng)
    return contest_with_order(left, right, order, rng)


class QuadraticProductMenu(ProductMenu):
    """Cache two fixed-order pilot streams per alternative across exact pair contests."""

    def __init__(self, rows):
        super().__init__(rows)
        self._costs = {}

    def _first_wins(self, a, b, rng):
        if (a, b) not in self.orders:
            for index in (a, b):
                if index not in self._costs:
                    row = self.rows[index]
                    self._costs[index] = [_pilot_cost(coin, len(row), rng) for coin in row]
            self.orders[a, b] = stream_order(self._costs[a], self._costs[b])
        return contest_with_order(self.rows[a], self.rows[b], self.orders[a, b], rng)
