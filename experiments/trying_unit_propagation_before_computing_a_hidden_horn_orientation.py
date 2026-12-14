"""Unit-refutation backdoor baseline on the same recovered corner lists."""
from itertools import combinations

from check_horn_deletions_that_change_under_identical_mixed_rows import (
    corner_list, groups, hidden, masks, presentations, recover, values, point,
)
from recovering_the_activated_cubic_system_from_one_hidden_map import bits


def fails(rows, fixed, word):
    """Repeated unit restriction, sound even if no backdoor is present."""
    while True:
        for m, v in rows:
            if (v ^ word) & m & fixed:
                continue
            free = m & ~fixed
            if not free:
                return True
            if free.bit_count() == 1:
                fixed |= free
                word |= free & ~v
                break
        else:
            return False


def attempt(n, rows, budget):
    for subset in combinations(range(n), min(n, budget)):
        fixed = sum(1 << i for i in subset)
        full = (1 << n)-1
        undecided = False
        for choice in range(1 << len(subset)):
            word = sum(1 << subset[i] for i in bits(choice))
            if fails(rows, fixed, word):
                continue
            mask = fixed
            for i in bits(full ^ fixed):
                bit = 1 << i
                mask |= bit
                if fails(rows, mask, word):
                    word |= bit
                    if fails(rows, mask, word):
                        undecided = True
                        break
            else:
                assert all(word & m != v for m, v in rows)
                return "YES", word
        if not undecided:
            return "NO", None
    return "OPEN", None


if __name__ == "__main__":
    F = [r for block in groups(2) for r in block[1:]]
    N, rows, names = hidden(9, masks(9, F), 9171)
    for z in presentations(recover(N, rows)):
        for k in (0, 1):
            ans, word = attempt(9, corner_list(z), k)
            if k:
                assert ans == "YES"
            if ans == "YES":
                witness = z.lift(word)
                assert not values(rows, point(N, witness))
                old = values(names[3:12], 2*witness+1)
                print("unit", k, len(rows), ans, old)
            else:
                print("unit", k, ans)
    # No hidden-Horn promise here. A complete triple forbids every word.
    bad = [(7, i) for i in range(8)]
    assert attempt(3, bad, 0)[0] == "OPEN"
    assert attempt(3, bad, 1)[0] == "OPEN"
    assert attempt(3, bad, 2)[0] == "NO"
