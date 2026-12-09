"""Verify exact local atom probabilities, every polynomial inequality and physical support."""

from dataclasses import replace
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_uniform_parity_prices_on_planted_parallel_sat_stars import EXPECTED_HASH, stars_with_contacts
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair
from local_window_prices_for_parallel_sat_parity_words import LocalWindowWord, load_certificate
from uniform_parity_prices_on_planted_parallel_sat_stars import parity, signed_cover_word


@cache
def pattern_at(a, ones, i):
    # Probability of one specified pattern on a named subset of size a, at total weight i.
    return (Fraction(comb(15-a, i-ones), comb(15, i)) if 0 <= i-ones <= 15-a else Fraction())


def literal_marginals(cert):
    tests = 0
    for a in range(cert.order+1):
        for b in range(cert.order-a+1):
            for u, v in product(range(a+1), range(b+1)):
                mass = sum(w * (pattern_at(a,u,i)*pattern_at(b,v,j)
                                + pattern_at(a,u,j)*pattern_at(b,v,i)) / 2
                           for (i,j), w in cert.primal.items())
                assert mass == Fraction(1, 2**(a+b))
                tests += 1
    return tests


def exact_checks():
    count = 0
    for p, k in product((0,1), (9,10)):
        c = load_certificate(p, k)
        count += literal_marginals(c)
        assert (c.probability > Fraction(2, 3)) == (k == 9)
        if k == 10:
            assert c.probability + c.sensitivity/Fraction(250000) < Fraction(2,3)
        bad_dual = dict(c.dual)
        bad_dual[0, 0] -= Fraction(1, 100000)
        try:
            replace(c, dual=bad_dual).verify()
        except ValueError as err:
            assert "dual" in str(err)
        else:
            raise AssertionError("accepted a damaged optimality certificate")
        print("parity, max window, probability, TV sensitivity", p, k, c.probability, float(c.sensitivity))
    print("all symmetry classes of complete specified local bit patterns", count, flush=True)


def printed_checks(decorated):
    raw = printed(stars_with_contacts(4), decorated)
    assert checksum(raw.printed) == EXPECTED_HASH[4, decorated]
    addresses = tuple(range(len(raw.rows)))
    prior = ParallelFiberRepair(raw, addresses, 1)
    total = 0
    rng = Random(265543)
    results = []
    for p, q in product((0,1), repeat=2):
        inp = dict.fromkeys(range(1,151), 0)
        inp[91], inp[121] = p, q
        initial = prior.named.canonical(inp)
        _, word = raw.complete(initial)
        _, paired, independent = prior.compared_words(word)
        direct, pure, _ = signed_cover_word(prior, word)
        assert direct == cost(raw, pure) == cost(raw, paired.physical) == cost(raw, independent.physical) == 0
        for k in (9, 10):
            reader = LocalWindowWord(raw.printed, addresses, 1, word, k)
            cert = reader.certificate
            assert cert.p == p
            passing = Fraction()
            checked = 0
            for (i, j), weight in cert.primal.items():
                orientations = sorted({(i,j), (j,i)})
                for left, right in orientations:
                    score, full = reader.fill_counts(left, right, rng)
                    assert cost(raw, full) == score == 5 * min(i,j)
                    diff = initial ^ prior.named.canonical(full)
                    assert not diff & prior.named.fiber.pinned
                    assert all(not parity(diff & block) for block in prior.groups.values())
                    assert all(not parity(diff & row) for row in raw.rows)
                    if score*16 < 45*len(addresses):
                        passing += weight/len(orientations)
                    checked += 1
            assert passing == cert.probability
            for _ in range(2):
                score, full = reader.draw(rng)
                assert cost(raw, full) == score
                checked += 1
            results.append((p,q,k,checked,str(passing)))
            total += checked
    print("format, clauses, total full words and all support tests",
          decorated, len(raw.printed), total, results, flush=True)
    return results


if __name__ == "__main__":
    exact_checks()
    assert printed_checks(False) == printed_checks(True)
