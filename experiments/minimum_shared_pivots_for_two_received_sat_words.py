"""Count the pivots that must agree in two passing words at a received exterior."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


def pivot_prices(rows, exterior):
    """For each pivot bit, count failed active rows in exterior orientations zero and one."""
    prices = [[0, 0], [0, 0]]
    for p, a, b in rows:
        first = exterior[abs(a)] ^ (a < 0)
        second = exterior[abs(b)] ^ (b < 0)
        if first == second:
            prices[int(p < 0)][first] += 1
    return tuple(tuple(bank) for bank in prices)


def options(price):
    return tuple((price[p][0], price[q][1], int(p == q), p, q)
                 for p, q in product((0, 1), repeat=2))


def summed_prices(prices):
    opposite = []
    gains = []
    for table in prices:
        loss = min(table[p][0] + table[1-p][1] for p in (0, 1))
        common = min(sum(bank) for bank in table)
        opposite.append(loss)
        gains.append(max(0, loss-common))
    return opposite, gains


def lower_count(opposite, gains, limit):
    total = sum(opposite)
    if total <= limit:
        return 0
    for used, gain in enumerate(sorted(gains, reverse=True), 1):
        total -= gain
        if total <= limit:
            return used
    return None


def paired_choices(prices, allowed):
    """Match conjugate cost tables using only their measured bank counts, up to pivot gauge."""
    groups = defaultdict(list)
    for index, table in enumerate(prices):
        key = tuple(sorted(table))
        groups[key].append(index)
    pairs = []
    for key in sorted(groups):
        twin = tuple(sorted((b, a) for a, b in key))
        if twin not in groups or len(groups[twin]) != len(groups[key]):
            return None
        if key < twin:
            pairs.extend(zip(groups[key], groups[twin]))
        elif key == twin:
            group = groups[key]
            if len(group) % 2:
                return None
            pairs.extend(zip(group[::2], group[1::2]))

    result = [None] * len(prices)
    _, gains = summed_prices(prices)
    pairs.sort(key=lambda ij: (-gains[ij[0]], ij))
    for j, (left, right) in enumerate(pairs):
        common = j < allowed//2 and gains[left] > 0
        candidates = [t for t in options(prices[left]) if t[2] == common]
        a, b, _, p, q = min(candidates, key=lambda t: (t[0]+t[1], t))
        mates = [t for t in options(prices[right]) if t[:3] == (b, a, int(common))]
        if not mates:
            raise ArithmeticError("conjugate price tables have no reversed assignment")
        result[left] = (p, q)
        result[right] = mates[0][3:]
    return tuple(result)


def feasible_choices(prices, limits, cap):
    """At each shared count and first loss keep the least second loss and its predecessor."""
    opposite, gains = summed_prices(prices)
    suffix = [[0] * (cap+1) for _ in range(len(prices)+1)]
    tail = [(0, 0)] * (len(prices)+1)
    for j in range(len(prices)-1, -1, -1):
        tail[j] = tuple(tail[j+1][d]+min(t[d] for t in prices[j]) for d in (0, 1))
        suffix[j][0] = opposite[j] + suffix[j+1][0]
        for h in range(1, cap+1):
            suffix[j][h] = opposite[j] + min(suffix[j+1][h], suffix[j+1][h-1]-gains[j])
    levels = [{(0, 0): (0, None, None)}]
    for j, table in enumerate(prices):
        following = {}
        choices = options(table)
        for used_cost, (second, _, _) in levels[-1].items():
            used, first = used_cost
            for a, b, common, p, q in choices:
                key = (used+common, first+a)
                value = second+b
                if (key[0] > cap or key[1]+tail[j+1][0] > limits[0] or
                        value+tail[j+1][1] > limits[1] or
                        key[1]+value+suffix[j+1][cap-key[0]] > sum(limits)):
                    continue
                if key not in following or value < following[key][0]:
                    following[key] = (value, used_cost, (p, q))
        if not following:
            return None
        # A smaller first cost and no greater second cost dominates at the same shared count.
        kept = {}
        best = {}
        for key in sorted(following):
            used = key[0]
            second = following[key][0]
            if used not in best or second < best[used]:
                best[used] = second
                kept[key] = following[key]
        levels.append(kept)

    key = min(levels[-1], key=lambda k: (k[0], max(k[1], levels[-1][k][0]), k[1]))
    result = []
    for level in reversed(levels[1:]):
        _, key, values = level[key]
        result.append(values)
    return tuple(reversed(result))


@dataclass
class SharedPivotResult:
    minimum: int | None
    sum_lower: int | None
    opposite_sum: int
    paired: bool
    costs: tuple
    words: tuple


def minimum_shared_native_pair(printed, exterior=None, *, limits=None):
    """Minimize equal physical pivot bits subject to both literal loss caps at complementary exteriors."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    pivots = [star.pivot for star in source.stars]
    sites = {abs(v) for row in source.rows for v in row[1:]}
    if exterior is None:
        exterior = dict.fromkeys(sites, 0)
    elif any(v not in exterior or exterior[v] not in (0, 1) for v in sites):
        raise ValueError("expected a Boolean assignment on every received exterior site")
    else:
        exterior = {v: exterior[v] for v in sites}
    if limits is None:
        limits = ((45*len(pivots)-1)//16,) * 2
    if len(limits) != 2 or any(type(k) is not int or k < 0 for k in limits):
        raise ValueError("expected two nonnegative integer loss caps")

    prices = [pivot_prices(source.rows[30*j:30*j+30], exterior) for j in range(len(pivots))]
    opposite, gains = summed_prices(prices)
    lower = lower_count(opposite, gains, sum(limits))
    optimum = [min(options(t), key=lambda s: (s[0]+s[1], s[2], s[3:])) for t in prices]
    choices = tuple(t[3:] for t in optimum)
    possible = all(sum(t[d] for t in optimum) <= limits[d] for d in (0, 1))
    paired = False
    if possible:
        if lower is None:
            raise ArithmeticError("two feasible individual minima violate the summed bound")
        upper = sum(p == q for p, q in choices)
        if limits[0] == limits[1]:
            mirrored = paired_choices(prices, lower + lower%2)
            if mirrored is not None:
                paired = True
                choices = mirrored
                upper = sum(p == q for p, q in choices)
        # Near the summed threshold most partial assignments have no affordable continuation.
        cap = lower
        while cap < upper:
            improved = feasible_choices(prices, limits, cap)
            if improved is not None:
                choices = improved
                break
            if cap == upper-1:
                break
            cap = min(upper-1, lower+2*(cap-lower)+1)

    mapping = {abs(v): abs(v) for row in printed for v in row}
    words, costs = [], []
    for d in (0, 1):
        raw = {v: bit ^ d for v, bit in exterior.items()}
        raw.update((pivot, pair[d]) for pivot, pair in zip(pivots, choices))
        paid = sum(table[pair[d]][d] for table, pair in zip(prices, choices))
        word, cost = lift_literal_word(printed, source.rows, decorated, mapping, raw, paid)
        words.append(word)
        costs.append(cost)
    if possible != all(cost <= limit for cost, limit in zip(costs, limits)):
        raise ArithmeticError("physical costs disagree with feasibility")
    used = sum(p == q for p, q in choices) if possible else None
    return SharedPivotResult(used, lower, sum(opposite), paired, tuple(costs), tuple(words))
