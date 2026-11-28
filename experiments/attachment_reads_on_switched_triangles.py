"""Native passing words from partial named reads of the switched triangle family."""

from fractions import Fraction
from math import comb


FLAT = (0, 0, 0)
TURN = (1, 1, 0)


def strict_budget(pair_count):
    """Maximum number of wrong triangles in a canonically completed passing word."""
    if pair_count < 1:
        raise ValueError("the instance needs a positive number of pairs")
    return (117 * pair_count - 1) // 128


def optimal_guess_count(unread, budget):
    if unread <= budget:
        return 0
    return unread - budget % 2


def one_word_probability(unread, budget):
    """Minimax probability for a nonnegative integer wrong-triangle allowance."""
    if unread < 0 or budget < 0:
        raise ValueError("counts must be nonnegative")
    if unread <= budget:
        return Fraction(1)
    guesses = optimal_guess_count(unread, budget)
    max_errors = (budget - unread + guesses) // 2
    return Fraction(sum(comb(guesses, i) for i in range(max_errors + 1)), 1 << guesses)


def complete_records(records):
    """Lift named differences through the shared spine, using no attachment names."""
    n = len(records)
    if n < 2 or n % 2:
        raise ValueError("use an even positive number of triangles")
    word = {1: 0}
    for j, (first, second, third) in enumerate(records):
        if any(bit not in (0, 1) for bit in (first, second, third)) or first ^ second ^ third:
            raise ValueError("a geometric triangle record must be binary and even")
        left = 2 * j + 1
        middle, right = left + 1, left + 2
        word[middle] = word[left] ^ first
        word[right] = word[middle] ^ second
        for role, start in enumerate((left, middle, right)):
            word[2 * n + 2 + 3 * j + role] = 1 - word[start]
    word.update(dict.fromkeys(range(5 * n + 2, 11 * n + 2), 1))
    return word


def complete_actions(actions):
    """Zero or one guesses a pair's switch; None gives both triangles flat records."""
    records = []
    for switch in actions:
        if switch is None:
            records.extend((FLAT, FLAT))
        elif switch == 0:
            records.extend((FLAT, TURN))
        elif switch == 1:
            records.extend((TURN, FLAT))
        else:
            raise ValueError("a pair action must be zero, one or None")
    return complete_records(records)


def read_template(pair_count, revealed):
    if any(j not in range(pair_count) or bit not in (0, 1) for j, bit in revealed.items()):
        raise ValueError("invalid named attachment answer")
    actions = [revealed.get(j) for j in range(pair_count)]
    return actions, [j for j in range(pair_count) if j not in revealed]


def random_candidate(pair_count, revealed, rng):
    budget = strict_budget(pair_count)
    actions, unread = read_template(pair_count, revealed)
    guesses = optimal_guess_count(len(unread), budget)
    mask = rng.getrandbits(guesses)
    for i, j in enumerate(unread[:guesses]):
        actions[j] = (mask >> i) & 1
    return complete_actions(actions)


def four_wise_columns(count):
    """Greedily exclude all sums of up to three previously used binary columns."""
    forbidden = {0}
    columns = []
    new = 1
    for _ in range(count):
        while new in forbidden:
            new += 1
        forbidden.add(new)
        for i, a in enumerate(columns):
            forbidden.add(new ^ a)
            for b in columns[:i]:
                forbidden.add(new ^ a ^ b)
        columns.append(new)
    return columns


def covering_guesses(unread, deficit):
    """Deterministically meet a positive correlation deficit against every switch word."""
    if not 1 <= deficit <= unread:
        raise ValueError("use a positive deficit at most the unread length")
    blocks = (6 * deficit**2 + unread - 1) // unread
    if blocks >= unread:
        yield from range(1 << unread)
        return
    size, extra = divmod(unread, blocks)
    lengths = [size + int(i < extra) for i in range(blocks)]
    columns = four_wise_columns(max(lengths))
    for seed in range(1 << max(columns).bit_length()):
        signs = sum(((seed & col).bit_count() % 2) << i for i, col in enumerate(columns))
        base = offset = 0
        flips = [0]
        for length in lengths:
            block = (1 << length) - 1
            base |= (signs & block) << offset
            flips += [mask | (block << offset) for mask in flips]
            offset += length
        for mask in flips:
            yield base ^ mask


def deterministic_candidates(pair_count, revealed):
    budget = strict_budget(pair_count)
    actions, unread = read_template(pair_count, revealed)
    if len(unread) <= budget:
        yield complete_actions(actions)
        return
    for mask in covering_guesses(len(unread), len(unread) - budget):
        for i, j in enumerate(unread):
            actions[j] = (mask >> i) & 1
        yield complete_actions(actions)
