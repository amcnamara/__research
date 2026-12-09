"""Exercise the optimal uniform-marginal price and score the planted full words."""

from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_double_star_couplings_at_the_original_sat_verifier import add_star, fixed_stars
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair
from uniform_parity_prices_on_planted_parallel_sat_stars import (
    bank_minimum, parity, priced_numbered_word,
)

EXPECTED_HASH = {
    (3, False): "137664609f7c57a033228514849e2859111d5aa122db65b5a826e067931f113f",
    (3, True): "65699c2ecf827b7c912a8d84acb2b95ac5f556717ee696411439cf9614d99bc2",
    (4, False): "ec22bf8a73ae9ecb2aeda135d804d0db32c8adb7d182307fd26dbf9f56db242c",
    (4, True): "a5f1d7ea71ffa7f4a3e99f45b42fc3da2660a828c2fb5be15f66b1c4b5130b19",
}


def numerical():
    partitions = [(a, b) for a in range(16) for b in range(16 - a)]
    for left, right in product(partitions, repeat=2):
        total = sum(min(a, b) for a, b in product(left, right))
        assert total >= min(sum(left), sum(right))
    means = []
    for p in (0, 1):
        price = bank_minimum(15, p)
        assert 4 * price < Fraction(450, 16) and 5 * price > Fraction(495, 16)
        # Integrate all 2^30 signings of the other shore, then the first parity word.
        orbit = sum(Fraction(comb(15, k) * comb(15, l), 2**29)
                    * sum(Fraction(min(a, b) * comb(k, a) * comb(l, b), 2**(k+l))
                          for a in range(k+1) for b in range(l+1))
                    for k in range(16) for l in range(16) if (k+l) % 2 == p)
        base = Fraction(405989817103029675, 2**57)
        delta = Fraction(comb(28, 14), 4**30)
        assert orbit == base + (-1)**p * delta > Fraction(45, 16)
        means.append(orbit)
    print("four-pattern conditional partitions, all-free exact mean at both parities",
          len(partitions)**2, *means, flush=True)


def stars_with_contacts(unaries, wrong=False, *, cells=1):
    stars = []
    left_signs = [i % 5 in (0, 2) for i in range(30)]
    base = [i % 7 in (0, 3, 6) for i in range(30)]
    for cell in range(cells):
        u, v = 3 + 2*cell, 4 + 2*cell
        for flips in product((0, 1), repeat=2):
            signs = [bit ^ flips[i//15] for i, bit in enumerate(base)]
            if wrong and flips == (1, 1):
                signs[0] ^= 1
            add_star(stars, u, v, range(30), left_signs, signs)
        for _ in range(unaries):
            add_star(stars, 1, u, range(30), [0]*30, left_signs)
    fixed_stars(stars, (0, 0, 0)*cells)
    return stars


def received(unaries, decorated, wrong=False):
    native = printed(stars_with_contacts(unaries, wrong), decorated)
    addresses = tuple(range(len(native.rows)))
    solver = ParallelFiberRepair(native, addresses, 1)
    assert len(solver.named.free) == 2 and solver.named.fiber.pinned.bit_count() == 90
    if not wrong:
        assert checksum(native.printed) == EXPECTED_HASH[unaries, decorated]
    results = []
    rng = Random(903116)
    for p, q in product((0, 1), repeat=2):
        raw = dict.fromkeys(range(1, 151), 0)
        raw[91], raw[121] = p, q
        start, incoming = native.complete(solver.named.canonical(raw))
        assert cost(native, incoming) == start
        if wrong:
            try:
                priced_numbered_word(native.printed, addresses, 1, incoming)
            except ValueError as exc:
                assert "right signs" in str(exc) or "sign patterns" in str(exc)
                return
            raise AssertionError("accepted the altered right sign")
        price, loss, full, covered = priced_numbered_word(native.printed, addresses, 1, incoming)
        old_best, paired, independent = solver.compared_words(incoming)
        assert cost(native, full) == loss == 0 and covered == (price.constrained_group,)
        assert price.baseline == 0 and price.unary_stars == unaries
        assert price.mean == (unaries + 1) * bank_minimum(15, p)
        assert (price.mean < Fraction(45*len(addresses), 16)) == (unaries == 3)
        assert paired.mean == independent.mean >= price.mean and not paired.plans
        initial = solver.named.canonical(incoming)
        for word, claimed in [(paired.physical, paired.loss), (independent.physical, independent.loss),
                              (full, loss)]:
            assert cost(native, word) == claimed
            diff = initial ^ solver.named.canonical(word)
            assert not diff & solver.named.fiber.pinned
            assert all(parity(diff & block) == 0 for block in solver.groups.values())
            assert all(not parity(diff & row) for row in native.rows)
        # Feed actual reference words through the attaining bijection and optimizer.
        free = solver.named.free
        left = free[price.constrained_group]
        right = free[price.partner_group]
        samples = []
        for _ in range(3):
            first = rng.getrandbits(left.bit_length()) & left
            if parity((first ^ initial) & left):
                first ^= left & -left
            second = sum(((first >> i & 1) ^ f) << j for i, j, f in price.bijection)
            assert not parity((second ^ initial) & right)
            candidate = (initial & ~(left | right)) | first | second
            score, named = native.complete(candidate)
            k = next(i for i, groups in enumerate(solver.named.rosters)
                     if set(groups) == {price.constrained_group, price.partner_group})
            side = 2 * solver.named.rosters[k].index(price.constrained_group)
            vulnerable = [int(first >> row[side] & 1) == row[side+1] for row in solver.rows[k]]
            expected = (1 + unaries) * min(sum(vulnerable[:15]), sum(vulnerable[15:]))
            assert cost(native, named) == score == expected
            samples.append(score)
        results.append((p, q, price.mean, paired.mean, start, old_best.loss, loss, samples))
    print("received unary count, format, SHA-256, pivots, clauses, and parity rows",
          unaries, decorated, checksum(native.printed), len(addresses), len(native.printed),
          results, flush=True)
    return results


if __name__ == "__main__":
    numerical()
    for count in (3, 4):
        assert received(count, False) == received(count, True)
    for fmt in False, True:
        received(4, fmt, wrong=True)
    print("both altered received sign packets rejected", flush=True)
