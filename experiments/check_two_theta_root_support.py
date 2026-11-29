"""Enumerate all crossed parallel pairs and their arbitrary endpoint readouts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from random import Random

from check_return_support_on_two_quaternary_cycles import mixed_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from return_support_on_two_quaternary_cycles import CROSSED
from root_support_on_mixed_quaternary_additions import DIGITS, quotient, suppress_regions
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw
from two_theta_root_support import ThetaRootLaw, charge_floor, find_pair, theta_floor


def theta_profiles():
    frames = tuple(permutations(DIGITS))
    tables = set()
    support = Counter()
    for f, g in product(CROSSED, frames):
        tab = Counter(((a+b) % 4, (f[a]+g[b]) % 4) for a, b in product(DIGITS, repeat=2))
        support[len(tab)] += 1
        assert len(tab) >= 9
        tables.add(tuple(sorted(tab.items())))
    profiles = set()
    for tab, f, g in product(tables, frames, frames):
        law = [0]*4
        for (a, b), count in tab:
            law[(f[a]+g[b]) % 4] += count
        assert sum(law) == 16 and sum(bool(x) for x in law) >= 3
        profiles.add(tuple(sorted(law)))
    least = min(sum(x*y for x, y in zip(a, reversed(b))) for a, b in product(profiles, repeat=2))
    assert least == 32
    return dict(support), len(tables)*len(frames)**2, len(profiles), F(least,256)


def charge_controls():
    frames = tuple(permutations(DIGITS))
    sources = set()
    for comb in combinations_with_replacement(DIGITS, 4):
        sources.add(tuple(F(comb.count(i), 4) for i in DIGITS))
    for a, b in product(sources, repeat=2):
        exact = min(sum(a[i]*b[f[i]] for i in DIGITS) for f in frames)
        assert charge_floor({0:a, 1:b}) == exact
    return len(sources)**2


def literal():
    rng = Random(1234)
    rows = mixed_rows(3, rng)
    law = ClosedQuaternaryLaw(rows)
    reduced = suppress_regions(*quotient(law))
    pair = find_pair(*reduced)
    assert pair and theta_floor(*reduced, pair) == F(1,128)
    candidate = ThetaRootLaw(rows, pair=pair, after_suppression=True)
    assert candidate.lower == F(1,128) and not loss(literal_masks(rows), candidate.draw(rng))
    try:
        theta_floor(*reduced, (pair[0], pair[0]))
    except ValueError:
        pass
    else:
        raise AssertionError("two copies of one theta cannot be treated independently")
    return len(rows), candidate.lower, tuple(sum(len(p)-2 for p in t)+2 for t in pair)


if __name__ == "__main__":
    print("parallel cell support, readouts, distinct profiles and least joined mass", theta_profiles(), flush=True)
    print("all pairwise four-draw charge profiles", charge_controls(), flush=True)
    print("literal row count, expected-trial certificate and disjoint region sizes", literal(), flush=True)
