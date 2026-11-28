"""Exact local drift, literal projected generators, and extinction controls with quiet cores."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph, pin_rows
from guard_drift_in_the_split_expander import guard_profile, potential4, sparse_basin
from repairing_printed_failed_clauses import walk
from walking_after_mandatory_occurrence_splitting import SplitRows


def descents(word, length):
    following = (word >> 1) | ((word & 1) << (length-1))
    return (word & ~following).bit_count()


def local_classes():
    # Each of the eight guard copies belongs to the row at its slot; dummy copies
    # start with row two. Group guard words only when every remaining test agrees.
    rows = pin_rows(1, 2, 3, 4, 5)[2:]
    candidates = Counter()
    for a, b in product(range(256), repeat=2):
        mask = sum(1 << j for j, row in enumerate(rows)
                   if (a >> (j+2)) & 1 != (row[0] > 0) and (b >> (j+2)) & 1 != (row[1] > 0))
        h = a.bit_count()+b.bit_count()
        candidates[h, descents(a, 8)+descents(b, 8), mask] += 1
    checked = exact = 0
    for word in range(64):
        d, cd = word.bit_count(), descents(word, 6)
        for (h, cg, mask), count in candidates.items():
            f = cg+cd
            delta = -42*cg-12*cd
            for j, row in enumerate(rows):
                if not mask >> j & 1 or (word >> j) & 1 == (row[2] > 0):
                    continue
                f += 1
                for lit in row:
                    step = 1 if lit > 0 else -1
                    changed = potential4(h, d+step) if abs(lit) == 5 else potential4(h+step, d)
                    delta += changed-potential4(h, d)
            assert delta <= -12*f
            if f and delta == -12*f:
                exact += count
            checked += count
    assert checked == 1 << 22 and exact > 0
    # A dummy descent with both guards zero forces B>=3/2. Coherent guard
    # word (0,1), all dummy copies zero, gives exactly two opposite guard
    # changes and one dummy birth. Thus 2A-5B>=3 is attained as well.
    assert descents(1, 6) == 1
    h, d = 8, 0
    delta = potential4(h+1, d)+potential4(h-1, d)+potential4(h, d+1)-3*potential4(h, d)
    assert delta == -12
    return checked, len(candidates), exact


def direct_potential(model, k, bits):
    total = 0
    for j in range(k):
        guard = 4*k+3*j+1
        h = sum(bits[i-1] for v in (guard, guard+1) for i in model.fibers[v])
        d = sum(bits[i-1] for i in model.fibers[guard+2])
        total += 21*h*(32-h)+6*d*(6-d)
    return total


def literal_generators(rng):
    states = branches = 0
    for k in (4, 8, 12):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        for trial in range(32):
            bits = [rng.randrange(2) for _ in range(model.sites)]
            if trial < 4:
                for name, fiber in model.fibers.items():
                    role = 0 if name <= 2*k else 1 if name <= 4*k else 2+(name-4*k-1) % 3
                    for j, v in enumerate(fiber):
                        bits[v-1] = (int(EXPECTED[role][j]) if trial == 0 else
                                     0 if trial == 1 or (trial == 2 and name <= 4*k) else 1)
            profile = guard_profile(model, k, bits)
            f, choices = model.physical_choices(bits)
            assert f == profile.loss and sum(choices.values()) == 3*f
            assert profile.potential4 == direct_potential(model, k, bits)
            assert 0 <= profile.potential4 <= 5430*k
            actual = 0
            for site, multiplicity in choices.items():
                if site is not None:
                    bits[site-1] ^= 1
                    delta = direct_potential(model, k, bits)-profile.potential4
                    bits[site-1] ^= 1
                    assert abs(delta) <= 651
                    actual += multiplicity*delta
            assert actual == profile.drift12 <= -12*f+6*profile.core_cost2
            assert profile.core_cost2 <= 458*profile.active_p+20*profile.active_q
            states += 1
            branches += 3*f
    return states, branches


def guard_only_runs(rng):
    lengths = []
    for k in (4, 12, 32):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        for _ in range(8):
            bits = [rng.randrange(2) for _ in range(model.sites)]
            for name in range(1, 4*k+1):
                for v in model.fibers[name]:
                    bits[v-1] = 0
            end, f, steps = walk(model.printed, bits, 1, 100000, rng)
            p = guard_profile(model, k, end)
            assert f == p.loss == p.active_q == p.active_p == p.potential4 == 0
            lengths.append(steps)
    return len(lengths), min(lengths), max(lengths)


def basin_parameters():
    for beta in (F(1, 2), F(1, 4), F(1, 64)):
        deadline, density = sparse_basin(beta)
        p = F(1, 1 << (4*deadline))
        a = beta/458
        assert density == a*p/4 and beta*deadline/2-F(2715, 2) >= 1
        # The certified density is tiny, but permits arbitrarily many initial sites.
        k = 8*density.denominator
        h, limit = int(k*density), (k*a).__ceil__()
        assert h >= 8 and 2*h <= (limit-1)*p and limit-1 >= a*k/2
    return 3, sparse_basin(F(1, 2))[0]


if __name__ == "__main__":
    rng = Random(19214)
    print("Clamped guard/dummy words, guard signatures and tight positive-loss words:",
          local_classes(), flush=True)
    print("Full printed states and native marked exits:", literal_generators(rng), flush=True)
    print("Quiet-core native runs and minimum/maximum absorption steps:", guard_only_runs(rng), flush=True)
    print("Positive density controls and beta=1/2 clock deadline:", basin_parameters(), flush=True)
