"""Audit the optimal noisy ten-site observer on every native support and signed read."""

from dataclasses import replace
from fractions import Fraction
from itertools import product
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_uniform_parity_prices_on_planted_parallel_sat_stars import EXPECTED_HASH, stars_with_contacts
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair
from local_window_prices_for_parallel_sat_parity_words import LocalWindowWord
from uniform_parity_prices_on_planted_parallel_sat_stars import parity
from variation_needed_for_local_parity_sat_passage import load_variation, ten_site_observation, window_tables


def verify_atoms(w):
    cells = list(w.table)
    radius = w.verify()
    total_reference = Fraction()
    for (a,b), d, events in window_tables(cells):
        local = Fraction()
        gain = Fraction()
        for (u,v), (counts, uniform) in events.items():
            actual = sum(x*count for x,count in zip(w.table.values(),counts,strict=True))/d
            difference = actual - uniform
            local += abs(difference)/2
            score = w.scores.get((a,b,u,v), 0)
            gain += score*difference
            total_reference += score*uniform
        assert local == radius and gain == w.split_weights[a,b]*radius
    assert w.constant + w.reward*Fraction(2,3) - total_reference == radius
    try:
        replace(w, reward=w.reward+Fraction(1,10000)).verify()
    except ValueError as ex:
        assert "pay for" in str(ex)
    else:
        raise AssertionError("an invalid local test was accepted")
    return radius


def native_replay(fmt):
    raw = printed(stars_with_contacts(4), fmt)
    assert checksum(raw.printed) == EXPECTED_HASH[4, fmt]
    addr = tuple(range(len(raw.rows)))
    previous = ParallelFiberRepair(raw, addr, 1)
    rng = Random(81517)
    totals = []
    for p, q in product((0,1), repeat=2):
        inp = dict.fromkeys(range(1,151), 0)
        inp[91], inp[121] = p,q
        initial = previous.named.canonical(inp)
        _, incoming = raw.complete(initial)
        reader = LocalWindowWord(raw.printed, addr, 1, incoming, 10)
        w = load_variation(p)
        first_names = {abs(reader.native.mapping[reader.native.sites[i]]) for i, _, _ in reader.cell.bijection}
        assert len(first_names) == 30
        results = reads = 0
        mass = Fraction()
        for (i,j), weight in w.table.items():
            ways = sorted({(i,j),(j,i)})
            for a,b in ways:
                score, full = reader.fill_counts(a,b,rng)
                assert cost(raw, full) == score
                diff = initial ^ previous.named.canonical(full)
                assert not diff & previous.named.fiber.pinned
                assert all(not parity(diff & block) for block in previous.groups.values())
                if 16*score < 45*len(addr):
                    mass += weight/len(ways)
                queried = []
                def read(name):
                    queried.append(name)
                    assert name in first_names
                    return full[name]
                bit = ten_site_observation(reader, w, read, rng)
                assert type(bit) is bool and len(queried) == len(set(queried)) == 10
                reads += len(queried)
                results += 1
        assert mass == Fraction(2,3)
        score, full = reader.draw_table(w.table,rng)
        assert score == cost(raw, full)
        totals.append((p,q,results+1,reads))
    print("layout, original clauses, parity, word and named read totals", fmt, len(raw.printed), totals, flush=True)
    return totals


if __name__ == "__main__":
    for p in (0,1):
        w = load_variation(p)
        r = verify_atoms(w)
        assert (Fraction(3,100000) < r < Fraction(31,1000000) if p == 0
                else Fraction(179,1000000) < r < Fraction(18,100000))
        print("parity, exact variation, passing mass, active splits", p, r, Fraction(2,3),
              len(w.split_weights), flush=True)
    assert native_replay(False) == native_replay(True)
