"""Input-only old-formula inversion on actual signed and unsigned scrambled prints."""

from array import array
from argparse import ArgumentParser
from fractions import Fraction
from itertools import chain, permutations, product
from math import gcd, isqrt
from random import Random

from check_random_row_on_the_robust_parity_reprint import old_formula
from check_sat_loss_at_five_row_junctions import print_native
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from recover_old_clauses_from_robust_reprints import (
    RecoveredSource, binary_loss_bounds, cover_energy_interval, decode_native, decode_scopes,
    pinned_bipartite_bounds,
)
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from stable_signed_colors_on_robust_reprints import batched_cover, passive_paths


def canonical(rows):
    names = sorted({abs(v) for c in rows for v in c})
    def form(assignment):
        labels = dict(zip(names, assignment))
        return tuple(sorted(tuple(sorted(labels[abs(v)]*(1 if v > 0 else -1) for v in c)) for c in rows))
    return min(form(perm) for perm in permutations(range(1, len(names)+1)))


def coprime_step(n, wanted):
    step = wanted % n or 1
    while gcd(step, n) != 1:
        step += 1
    return step


def print_rows(ordinary, raw_sites, decorated, seed=None, unsigned=False):
    """Stream the literal printer in an affine permutation of all physical row numbers."""
    flat = array('q', chain.from_iterable(ordinary))
    anchor = raw_sites+1
    _, last, (rows,) = print_native(((1,2,3),), decorated)
    private = last-4
    n = len(rows)*len(flat)//3
    sites = anchor + private*(len(flat)//3)
    step = coprime_step(n, n//7+2*seed+1) if seed is not None else 1
    nstep = coprime_step(sites, sites//3+2*seed+1) if seed is not None else 1
    row_number = seed % n if seed is not None else 0
    for _ in range(n):
        block, j = divmod(row_number, len(rows))
        output = []
        for x in rows[j]:
            u = abs(x)
            if u <= 3:
                name = flat[3*block+u-1]
            elif u == 4:
                name = anchor
            else:
                name = anchor+private*block+u-4
            signed = name if x > 0 else -name
            if seed is not None:
                renamed = 1 + ((abs(signed)-1)*nstep+seed) % sites
                signed = -renamed if (signed < 0) ^ (renamed.bit_count() % 2) else renamed
            output.append(abs(signed) if unsigned else signed)
        if seed is not None:
            r = row_number % 3
            output = output[r:]+output[:r]
        yield tuple(output)
        row_number = (row_number+step) % n


def small_printer():
    rows = [(3,-1,2),(-3,2,4),(2,1,-3)]
    count = 0
    for d in (False, True):
        real = list(chain.from_iterable(print_native(rows, d)[2]))
        assert list(print_rows(rows, 4, d)) == real
        count += len(real)
    return count


def raw_controls():
    count = 0
    cases = [[tuple((-i if bit else i) for i, bit in zip((1,2,3), corner))]
             for corner in product((0,1), repeat=3)]
    cases.extend([old_formula(True), old_formula(False), [(1,-2,3), (1,-2,3), (-3,4,-2)]])
    for i, old in enumerate(cases):
        lift = RobustMatchingLift(old,13)
        true_scopes = {tuple(sorted(s)) for s, _ in raw_parity_rows(lift)}
        names = list(range(1,2*lift.fibers+1))
        Random(502+i).shuffle(names)
        received = {tuple(sorted(names[u-1] for u in s)) for s in true_scopes}
        found = decode_scopes(received,76*len(received),19)
        assert canonical(found.clauses) == canonical(old)
        assert found.gates == len(lift.gates)
        count += len(received)
    return len(cases), count


def full_print(old, decorated, seed, unsigned):
    lift = RobustMatchingLift(old,13)
    found = decode_native(print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, seed, unsigned))
    assert canonical(found.clauses) == canonical(old)
    assert found.gates == len(lift.gates)
    assert found.parity_rows == 4*len(lift.base)
    assert found.rows_per_block == (25 if decorated else 19)
    return found.printed_rows


def energy_controls(h, yes):
    old = batched_cover(h,yes)
    gates, paths = passive_paths(old)
    hubs = sum((isqrt(len(path)-1)+1)**2*count for path,count in paths.items())
    s = 496*gates+624*hubs
    result = []
    for a in (19,25):
        # Large prints use the proved inverse plus the actual gate and wire path inventories.
        guess = RecoveredSource(tuple(old), gates, s, 4*a*s, a)
        lo, hi, word = cover_energy_interval(guess)
        assert (word is not None) == yes
        assert 0 <= lo <= hi < 1 and hi-lo < Fraction(2,2**26)
        result.append(float((hi-lo)*2**25))
    return result


def spectral_controls():
    rng = Random(740615)
    count = 0
    for _ in range(250):
        rows = [(rng.choice((-1,1))*rng.randrange(1,4), rng.choice((-1,1))*rng.randrange(4,7))
                for _ in range(rng.randrange(1,35))]
        lo, hi = binary_loss_bounds(rows)
        def fails(c,w):
            return not any(((w >> (abs(x)-1)) & 1) ^ (x < 0) for x in c)
        actual = min(sum(fails(c,w) for c in rows) for w in range(64))
        assert lo <= actual <= hi
        triples = [(*c, rng.choice((-1,1))*rng.randrange(7,9)) for c in rows]
        low, high = pinned_bipartite_bounds(triples,(7,8))
        actual = min(sum(fails(c,w) for c in triples) for w in range(256))
        assert low <= actual <= high
        count += 320
    return count


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--full-matched', action='store_true', help='also stream the four 20M/26M-row fixtures')
    args = parser.parse_args()
    print("Original microscopic emitter comparisons", small_printer(), flush=True)
    print("Scrambled raw old-formula checks", raw_controls(), flush=True)
    for old, d, seed, erase in [([(-1,-2,-3)],False,211,False),
                               ([(1,-2,3)],True,809,True)]:
        print("Fully anonymous original rows, decorated and all-positive presentation",
              full_print(old,d,seed,erase), d, erase, flush=True)
    print("Exhaustive old words in signed spectral and pinned bounds", spectral_controls(), flush=True)
    for h in (32,64):
        for yes in (False,True):
            print("Two-sheet interval radius relative to tolerance, both printers",
                  h, yes, energy_controls(h,yes), flush=True)
    if args.full_matched:
        for yes in (False,True):
            for d in (False,True):
                print("Full 16-clause inverse, old promise and printer",
                      full_print(old_formula(yes),d,423+31*yes+9*d,True),yes,d,flush=True)
