"""Check sharp marginal-only passage, cyclic shell sampling and two full physical formats."""

from fractions import Fraction
from math import comb, lcm
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_uniform_parity_prices_on_planted_parallel_sat_stars import stars_with_contacts
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair
from stratifying_uniform_parity_words_on_parallel_sat_stars import (
    StratifiedParitySampler, cyclic_shell_bound, cyclic_shells, lower_shells,
    maximum_limiting_passage, shell_weights,
)
from uniform_parity_prices_on_planted_parallel_sat_stars import parity, signed_cover_word

EXPECTED_HASH = {
    (3, False): "475206b2eff6657845d5cb5dd9607592ff94e2aa63448190c77ae2298fa58e05",
    (3, True): "991f88d0a5d76b57cbdce00705edf28548fe4445bfcb272514ea7c64a9317e9a",
    (6, False): "7c077c7613f8050da225462ed1a06fe3411042da4268ee20fe81c583948fa143",
    (6, True): "a203f5ff53e82a8e077e33cfd56e9d397f6beb66e47256335be1e3c54f0d0e8f",
}


def exact_probability_checks():
    caps = Fraction(153754767, 167772160), Fraction(39409959, 41943040)
    count = 0
    for p in (0, 1):
        w = shell_weights(p)
        assert sum(w) == 1
        shape = [min(i, j) for i in range(16) for j in range(16) if (i + j) % 2 == p]
        multiplicities = [comb(15, i) * comb(15, j) for i in range(16) for j in range(16)
                          if (i + j) % 2 == p]
        for unary in (3, 4):
            cutoff = Fraction(45*(7+unary), 16)
            chance = sum(m for z, m in zip(shape, multiplicities, strict=True) if (1+unary)*z < cutoff)
            chance = Fraction(chance, 2**29)
            assert (chance > Fraction(2,3)) == (unary == 3)
            cap = maximum_limiting_passage(w, cutoff / (1+unary))
            assert cap == (1 if unary == 3 else caps[p])
            print("parity, contacts, sharp one-cell and limiting passage", p, unary, chance, cap)
        for mass, n in ((Fraction(2,3), 3), (Fraction(3,4), 6), (Fraction(9,10), 292)):
            good, bad = lower_shells(w, mass)
            assert all(mass * g + (1 - mass) * b == source for g, b, source in zip(good, bad, w, strict=True))
            bound = cyclic_shell_bound(good, n)
            assert bound < Fraction(99*n, 16)
            for i in range(16):
                assert sum(cyclic_shells(good, n, Random(i))) <= bound
                count += 1
    # Exhaust every cyclic phase on a small two-shell and a small three-shell law.
    class Fixed:
        def __init__(self, i):
            self.i = i
        def randrange(self, d):
            assert 0 <= self.i < d
            return self.i
    for weights in ((Fraction(1,4), Fraction(3,4)), (Fraction(2,9), Fraction(4,9), Fraction(1,3))):
        for n in range(1, 11):
            d = lcm(n, *(w.denominator for w in weights))
            phases = [cyclic_shells(weights, n, Fixed(i)) for i in range(d)]
            assert max(map(sum, phases)) == cyclic_shell_bound(weights, n)
            for column in zip(*phases, strict=True):
                assert all(column.count(z) == w*d for z, w in enumerate(weights))
            count += d
    print("exact or bounded cyclic phase controls", count, flush=True)


def native_cells(n, mass, decorated):
    native = printed(stars_with_contacts(4, cells=n), decorated)
    assert checksum(native.printed) == EXPECTED_HASH[n, decorated]
    addr = tuple(range(len(native.rows)))
    assert len(addr) == 11*n
    old = ParallelFiberRepair(native, addr, 1)
    rows = []
    for p in (0, 1):
        raw = dict.fromkeys(range(1, 30*(3+2*n)+1), 0)
        for i in range(n):
            raw[30*(3+2*i)+1] = p
            raw[30*(4+2*i)+1] = 1 ^ (i % 2)
        _, incoming = native.complete(old.named.canonical(raw))
        reader = StratifiedParitySampler(native.printed, addr, 1, incoming, mass)
        assert len(reader.cells) == n and reader.p == p and reader.unary == 4
        assert reader.good_bound < Fraction(45*len(addr), 16) and reader.baseline == 0
        best, paired, unpaired = old.compared_words(incoming)
        direct, word, covered = signed_cover_word(old, incoming)
        assert len(covered) == n and cost(native, word) == best.loss == direct == 0
        assert cost(native, paired.physical) == paired.loss == cost(native, unpaired.physical)
        outcomes = []
        for seed in range(8):
            good, score, full = reader.draw(Random(seed))
            assert cost(native, full) == score
            diff = old.named.canonical(full) ^ old.named.canonical(incoming)
            assert not diff & old.named.fiber.pinned
            assert all(not parity(diff & block) for block in old.groups.values())
            assert all(not parity(diff & row) for row in native.rows)
            assert (16*score < 45*len(addr)) == good
            outcomes.append((good, score))
        assert {flag for flag, _ in outcomes} == {True, False}
        rows.append((p, reader.good_bound, outcomes))
    print("connected cells, common mass, layout, SHA256, pivots, clause count, actual rows", n, mass,
          decorated, checksum(native.printed), len(addr), len(native.printed), rows, flush=True)
    return rows


if __name__ == "__main__":
    exact_probability_checks()
    for cells, mass in ((3, Fraction(2,3)), (6, Fraction(3,4))):
        assert native_cells(cells, mass, False) == native_cells(cells, mass, True)
