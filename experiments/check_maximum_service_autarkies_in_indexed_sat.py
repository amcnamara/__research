"""Compare the autarky and the residual optimum against all smaller assignments."""

from collections import Counter
from itertools import combinations, product
from random import Random

from maxsat_words_at_bounded_indexed_matching_deficiency import truth
from physical_sat_words_from_maximum_service_autarkies import contained_autarky


def cost(rows, word):
    return sum(not any(truth(lit, word) for lit in row) for row in rows)


def check_fixed_assignment():
    rng = Random(720914)
    checked = Counter()
    for n in range(1, 8):
        sites = tuple(range(1, n+1))
        words = [dict(zip(sites, bits, strict=True)) for bits in product((0, 1), repeat=n)]
        subsets = [set(group) for k in range(n+1) for group in combinations(sites, k)]
        for j in range(120):
            rows = []
            for _ in range(rng.randrange(2, 17)):
                row = tuple(rng.choice(sites)*rng.choice((-1, 1)) for _ in range(rng.randrange(5)))
                rows.append(row)
                if rng.randrange(4) == 0:
                    rows.append(row)
            chosen = rng.choice(words)
            initial = {v: chosen[v] for v in sites if j % 3 or rng.randrange(3)}
            kept, residual = contained_autarky(rows, initial)
            largest = set()
            for subset in subsets:
                if not subset <= initial.keys():
                    continue
                if all(not any(abs(lit) in subset for lit in row) or
                       any(abs(lit) in subset and truth(lit, initial) for lit in row) for row in rows):
                    largest.update(subset)
                checked["candidate subsets"] += 1
            assert kept == {v: initial[v] for v in largest}
            assert min(cost(rows, w) for w in words) == min(cost(residual, w) for w in words)
            for word in words:
                assert cost(rows, word | kept) == cost(residual, word)
            checked["formulas"] += 1
            checked["complete extensions"] += len(words)
    return checked


if __name__ == "__main__":
    print("checked indexed autarkies and complete word costs", dict(check_fixed_assignment()))
