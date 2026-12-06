"""Compare full indexed MaxSAT and both conditional prices with exhaustive words."""

from itertools import product
from random import Random

from maxsat_words_at_bounded_indexed_matching_deficiency import indexed_clauses
from sat_words_by_maximum_matching_deficiency import matching_core
from sat_words_from_articulation_prices_at_physical_conflict_roots import articulation_word


def check_small():
    rng = Random(21331)
    assignments = 0
    roots = 0
    for i in range(1800):
        n = rng.randint(1, 8)
        rows = [tuple(rng.choice((-1, 1))*rng.randint(1, n) for _ in range(rng.randrange(5)))
                for _ in range(rng.randrange(14))]
        if rows and i%3 == 0:
            rows += [rows[0]]*2
        if i%5 == 0:
            rows += [(1,), (-1,), ()]
        scores = [sum(not any(bits[abs(lit)-1] ^ (lit < 0) for lit in row) for row in rows)
                  for bits in product(range(2), repeat=n)]
        assignments += len(scores)
        sites = {abs(lit) for row in rows for lit in row}
        for root in {None, min(sites, default=None), max(sites, default=None)}:
            prices = []
            word, cost = articulation_word(rows, limit=len(rows), root=root, prices=prices)
            assert set(word) == sites and cost == min(scores)
            assert all(p.deficit <= p.indexed_rows and p.unary_copies <= p.indexed_rows for p in prices)
            roots += 1
    print("literal multiset optima, enumerated complete words and rooted backtraces", 1800, assignments, roots)


def check_paid_cycle():
    for n in (3, 4, 9, 14, 21):
        cycle = tuple((i+1, (i+1)%n+1) for i in range(n))
        # Subtract two constant units at every variable, leaving one negative request.
        rows = cycle + tuple((sign*v,) for v in range(1, n+1) for sign in (-1, -1, -1, 1, 1))
        assert matching_core(indexed_clauses(cycle))[0] == 0
        prices = []
        _, cost = articulation_word(rows, limit=n, prices=prices)
        assert cost == 2*n+(n+1)//2
        assert [(p.bit, p.unary_copies, p.deficit) for p in prices] == [(0, n-1, n), (1, n-1, n-2)]
        try:
            articulation_word(rows, limit=n-1)
        except ValueError as exc:
            assert "exceeds" in str(exc)
        else:
            raise AssertionError("a raw matchable block hid an overbudget conditional multiset")
    print("actual conditioned deficit on the matchable cycle, root zero/one", n, n-2)


if __name__ == "__main__":
    check_small()
    check_paid_cycle()
