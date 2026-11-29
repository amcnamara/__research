"""Exact first-exit laws for periodically ordered product comparisons."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_exact_selection_from_products_of_local_coins import absorb, coin
from quadratic_toss_product_contests import (
    QuadraticProductMenu, contest_with_order, pilot_stream_order, quadratic_product_contest,
    stream_order,
)


def transitions(factors, raw_attempts):
    """Return (left, hold, right) probabilities for each residue."""
    if raw_attempts:
        return [(q/2, 1-(p+q)/2, p/2) for p, q in factors]
    return [(q/(p+q), F(0), p/(p+q)) for p, q in factors]


def first_exits(factors, deadline, *, raw_attempts=False, cost=None):
    """Mass of first hitting -L and +L at each integer time through deadline."""
    length = len(factors)
    assert length and deadline >= 0
    steps = transitions(factors, raw_attempts)
    alive = [{} for _ in range(deadline+1)]
    alive[0][0] = F(1)
    exits = [[F(0), F(0)] for _ in range(deadline+1)]
    for t, by_position in enumerate(alive):
        for x, mass in by_position.items():
            for dx, prob in zip((-1, 0, 1), steps[x % length]):
                if not prob:
                    continue
                duration = cost(x, dx) if cost else 1
                assert type(duration) is int and duration > 0
                when = t+duration
                if when > deadline:
                    continue
                y = x+dx
                if abs(y) == length:
                    exits[when][int(y > 0)] += mass*prob
                else:
                    future = alive[when]
                    future[y] = future.get(y, 0)+mass*prob
    return exits


def check_deadlines(factors, exits):
    odds = prod(p/q for p, q in factors)
    total_minus = total_plus = F(0)
    for minus, plus in exits:
        assert plus == odds*minus
        total_minus += minus
        total_plus += plus
        assert total_plus == odds*total_minus
        assert 0 <= total_minus+total_plus <= 1
    return total_minus+total_plus


def small_clocks():
    fair = (F(1), F(1))
    asymmetric = (F(1, 3), F(5, 7))
    factors = (fair, (F(3, 8), F(3, 8)), asymmetric, (F(4, 5), F(1, 4)))
    laws = deadlines = 0
    for length in range(1, 5):
        for table in product(factors, repeat=length):
            for raw in (False, True):
                exits = first_exits(table, 3*length+7, raw_attempts=raw)
                assert check_deadlines(table, exits) > 0
                laws += 1
                deadlines += len(exits)

    # Independent one-residue geometric and two-residue two-step formulas.
    p, q = asymmetric
    for t, pair in enumerate(first_exits((asymmetric,), 32, raw_attempts=True)):
        hold = 1-(p+q)/2
        expected = (0, 0) if not t else (hold**(t-1)*q/2, hold**(t-1)*p/2)
        assert tuple(pair) == expected
    for table in product(factors, repeat=2):
        (d0, _, u0), (d1, _, u1) = transitions(table, False)
        restart = u0*d1+d0*u1
        for t, pair in enumerate(first_exits(table, 32)):
            expected = ((0, 0) if t == 0 or t % 2 else
                        (restart**(t//2-1)*d0*d1, restart**(t//2-1)*u0*u1))
            assert tuple(pair) == expected
    return laws, deadlines


def ordered_clocks():
    low, high = (F(1, 3), F(1)), (F(1), F(1, 3))
    grouped = (low,)*6+(high,)*6
    alternating = (low, high)*6
    outcomes = []
    for table in (grouped, alternating):
        exits = first_exits(table, 256)
        outcomes.append(check_deadlines(table, exits))
        # Also test unequal product odds on the same two orderings.
        tilted = table+((F(2, 7), F(5, 9)),)
        for raw in (False, True):
            check_deadlines(tilted, first_exits(tilted, 72, raw_attempts=raw))
    slow, fast = outcomes
    assert slow < F(2, 25) and fast > F(3, 4)
    return slow, fast


def timing_controls():
    table = ((F(1, 5), F(2, 3)), (F(1), F(1, 7)), (F(1, 2), F(1)))
    lengths = (1, 4, 2)
    for raw in (False, True):
        exits = first_exits(table, 45, raw_attempts=raw,
                            cost=lambda x, dx: lengths[x % len(table)])
        assert check_deadlines(table, exits) > 0

    fair = (F(1), F(1))
    ordinary = first_exits((fair, fair), 4)
    plus_by_two = sum(plus for _, plus in ordinary[:3])
    minus_by_four = sum(minus for minus, _ in ordinary)
    assert (plus_by_two, minus_by_four) == (F(1, 4), F(3, 8))
    assert plus_by_two/minus_by_four == F(2, 3)

    # A fixed real-time deadline also biases a race if callbacks take
    # direction-dependent amounts of time. Both one-site coins always succeed.
    delayed = first_exits((fair,), 2, raw_attempts=True,
                          cost=lambda x, dx: 1 if dx > 0 else 2)
    assert delayed[1] == [0, F(1, 2)] and delayed[2] == [F(1, 2), 0]


def harmonic_pilots():
    # Directly sum the bounded geometric distribution, including its last
    # atom, and compare with the rational partial sum for -log p.
    identities = 0
    for p in (F(1), F(7, 8), F(2, 3), F(1, 2), F(1, 7)):
        h = [F(0)]
        rhs = F(0)
        for cap in range(1, 33):
            h.append(h[-1]+F(1, cap))
            rhs += (1-p)**cap/cap
            expected = sum(p*(1-p)**i*h[i] for i in range(cap)) + (1-p)**cap*h[cap]
            assert expected == rhs
            identities += 1
    return identities


def stream_controls():
    examples = 0
    for n in range(1, 4):
        for costs in product(range(3), repeat=2*n):
            left, right = costs[:n], costs[n:]
            order = stream_order(left, right)
            assert sorted(order) == list(range(2*n))
            assert [i for i in order if i < n] == list(range(n))
            assert [i-n for i in order if i >= n] == list(range(n))
            signed = [-left[i] if i < n else right[i-n] for i in order]
            # In log-base-two units these integer costs are exact for the
            # following primitive coins. Test every directed circular interval.
            drift_sign = 1 if sum(signed) >= 0 else -1
            cycle = signed*2
            for start in range(2*n):
                worst = min(drift_sign*sum(cycle[start:start+j]) for j in range(1, 2*n+1))
                assert worst >= -2*max(costs)
            odds = [F(2)**step for step in signed]
            assert absorb(odds) == prod(odds)/(1+prod(odds))
            examples += 1
    for n in (4, 8, 16, 32):
        order = stream_order([1]*n, [1]*n)
        ratios = [F(1, 3) if i < n else F(3) for i in order]
        grouped = [F(1, 3)]*n + [F(3)]*n
        assert absorb(grouped, time=True) >= 3**(n-1)
        assert absorb(ratios, time=True) <= 16*(2*n)**2
    return examples


class NeedBit(Exception):
    pass


class BitTape:
    """Expand every primitive oracle and fair control bit at its true mass."""
    def __init__(self, tape):
        self.tape = iter(tape)
        self.oracle_calls = 0

    def bernoulli(self, p):
        if p in (0, 1):
            return bool(p)
        try:
            return next(self.tape)
        except StopIteration:
            raise NeedBit(p) from None

    def getrandbits(self, k):
        assert k == 1
        return int(self.bernoulli(F(1, 2)))

    def primitive(self, p):
        self.oracle_calls += 1
        return self.bernoulli(p)


def exact_callback_law(contest, left, right, order, deadline):
    def coins(values):
        return [lambda rng, p=p: rng.primitive(p) for p in values]

    alpha, beta = coins(left), coins(right)
    pending = [((), F(1))]
    result = {True: F(0), False: F(0), None: F(0)}
    leaves = 0
    while pending:
        prefix, mass = pending.pop()
        rng = BitTape(prefix)
        try:
            output = contest(alpha, beta, order, rng, deadline=deadline)
        except NeedBit as ask:
            p, = ask.args
            pending.append((prefix+(False,), mass*(1-p)))
            pending.append((prefix+(True,), mass*p))
            continue
        assert output is None or type(output) is bool
        assert rng.oracle_calls <= deadline
        result[output] += mass
        leaves += 1
    assert sum(result.values()) == 1
    return result, leaves


def callback_controls():
    families = [
        ((F(1, 3),), (F(3, 4),), (0, 1)),
        ((F(1, 3),), (F(3, 4),), (1, 0)),
        ((F(1, 2), F(1)), (F(2, 3), F(3, 4)), (1, 2, 0, 3)),
    ]
    leaves = 0
    for left, right, order in families:
        n = len(left)
        active = [(left[i], F(1)) if i < n else (F(1), right[i-n]) for i in order]
        for cap in range(7):
            result, count = exact_callback_law(contest_with_order, left, right, order, cap)
            exits = first_exits(active, cap, raw_attempts=True)
            minus, plus = map(sum, zip(*exits))
            assert result == {True: plus, False: minus, None: 1-minus-plus}
            leaves += count
    return leaves


class ScriptedCoin:
    def __init__(self, failures):
        self.pilot = [outcome for run in failures for outcome in [False]*run+[True]]
        self.cost = sum(sum(F(1, j) for j in range(1, run+1)) for run in failures)
        self.calls = 0

    def __call__(self, rng):
        self.calls += 1
        return self.pilot[self.calls-1] if self.calls <= len(self.pilot) else True


def actual_draws():
    orders = set()
    n = 3
    for turn in range(7):
        def make_coins():
            return [ScriptedCoin([(turn*i+i*j+j) % 5 for j in range(n)]) for i in range(2*n)]

        coins = make_coins()
        left, right = coins[:n], coins[n:]
        order = pilot_stream_order(left, right, None)
        assert all(c.calls == len(c.pilot) for c in coins)
        assert order == stream_order([c.cost for c in left], [c.cost for c in right])
        orders.add(tuple(order))

        # The pilot tapes are fixed. Force every subsequent direction right or
        # left. Each factor of the winning stream must consume one *fresh* toss.
        for direction in (False, True):
            coins = make_coins()
            rng = BitTape([direction]*(2*n))
            assert quadratic_product_contest(coins[:n], coins[n:], rng) is direction
            for i, c in enumerate(coins):
                assert c.calls == len(c.pilot) + int((i < n) == direction)
    assert len(orders) >= 2

    rng = Random(203371)
    rows = ((F(1), F(1, 2)), (F(1, 2), F(1, 2)), (F(3, 4), F(1, 3)))
    menu = QuadraticProductMenu([[coin(p) for p in row] for row in rows])
    counts = [0]*len(rows)
    for _ in range(4800):
        counts[menu.draw(rng)] += 1
    weights = list(map(prod, rows))
    for count, weight in zip(counts, weights):
        assert abs(F(count, sum(counts)) - weight/sum(weights)) < F(1, 35)
    assert len(menu.orders) == 3 and all(len(order) == 4 for order in menu.orders.values())
    assert QuadraticProductMenu([()]).draw(rng) == 0
    assert {QuadraticProductMenu([(), (), ()]).draw(rng) for _ in range(48)} == {0, 1, 2}
    assert {contest_with_order([], [], [], rng, deadline=0) for _ in range(32)} == {False, True}
    return counts


def main():
    laws, deadlines = small_clocks()
    slow, fast = ordered_clocks()
    timing_controls()
    harmonic = harmonic_pilots()
    orders = stream_controls()
    transcripts = callback_controls()
    draws = actual_draws()
    print(f"{harmonic} harmonic sums, {orders} exact stream orders, "
          f"{transcripts} capped callback transcripts, sampled menu counts {draws}.")
    print(f"{laws} exact time laws, {deadlines} common deadlines. "
          f"Exit by move 256: grouped {float(slow):.8f}, alternating {float(fast):.8f}. "
          "Side-dependent deadlines change fair odds to 2/3.")


if __name__ == "__main__":
    main()
