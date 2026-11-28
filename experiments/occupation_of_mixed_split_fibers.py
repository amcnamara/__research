"""Verify the pure consistency comparison and the early native work burst."""

from fractions import Fraction as F
from itertools import product
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from repairing_printed_failed_clauses import failed
from walking_after_mandatory_occurrence_splitting import SplitRows


def neutral(word, width, j, slot):
    one, zero = 1 << j, 1 << ((j+1) % width)
    if word & one and not word & zero:
        if slot == 0:
            return word ^ one
        if slot == 1:
            return word ^ zero
    return word


def drift_checks():
    checks = 0
    for d in range(2, 9):
        for x in range(1 << d):
            s = x.bit_count()
            h = s*(d-s)
            descents = sum(((x >> j) & 1) > ((x >> ((j+1) % d)) & 1) for j in range(d))
            drift = 0
            for j, choice in product(range(d), range(3)):
                r = neutral(x, d, j, choice).bit_count()
                drift += r*(d-r)-h
                checks += 1
            assert drift == -2*descents
            assert bool(descents) == (0 < s < d)
            assert 3*h <= 48
    return checks


def restart_maps():
    checks = 0
    rng = Random(9221)
    for d in range(2, 9):
        for trial in range(50):
            blank = list(range(1 << d))
            words = blank.copy()
            touched = set()
            for step in range(40*d):
                j, slot = rng.randrange(d), rng.randrange(3)
                words = [neutral(x, d, j, slot) for x in words]
                blank = [neutral(x, d, j, slot) for x in blank]
                if rng.random() < .03:
                    for i in range(trial % 4, len(words), 7):
                        if (i+step) % 3:
                            words[i] ^= 1 << j
                            touched.add(i)
            for i, word in enumerate(words):
                assert i in touched or word == blank[i]
                if all(x in (0, (1 << d)-1) for x in blank) and i not in touched:
                    assert word in (0, (1 << d)-1)
                checks += 1
    return checks


def native_lane():
    controls = 0
    for size in (4, 8, 16, 32):
        arcs = oriented_graph(size, Random(812+size))
        model = SplitRows(frontend(size, arcs))
        word = [0]*model.clones
        for i, fiber in model.fibers.items():
            role = 0 if i <= 2*size else 1 if i <= 4*size else 2+(i-4*size-1)%3
            for v, value in zip(fiber, EXPECTED[role]):
                word[v-1] = int(value)
        seen = set()
        for j in range(2*size, 3*size):
            row_index = 8*size+2*j
            row = model.effective[row_index]
            assert failed(row, word)
            sites = set(map(abs, row))
            clocks = {i for i, r in enumerate(model.effective) if sites.intersection(map(abs, r))}
            assert len(clocks) == 7 and clocks.isdisjoint(seen)
            seen.update(clocks)
            assert row[0] < 0 and word[-row[0]-1] == 1
            controls += 1
    return controls


def constants():
    delta, rate, window = F(1, 2**20), F(1, 2**33), 48*36
    # Independent per-fiber attribution of the work clock by its chosen slot.
    mixed = F(1, 2**28)+rate*F(8,3)*480
    assert F(7, 2)*mixed < 3*delta/4
    assert 8*rate < delta/8 and 8*rate*window < F(1, 64)
    assert 2*delta < F(1, 2**18) and delta < F(1, 2000)
    assert 3*F(1, 5)-F(1, 16) > F(17, 32)
    assert F(15, 16)/63 > F(1, 100)  # e<3 in the isolated 1/7-clock experiment
    assert F(64, 7) < 12 and 2*12+F(1, 8) < F(53, 2)
    return window


if __name__ == "__main__":
    print("Neutral slot transitions:", drift_checks())
    print("Restarted neutral words:", restart_maps())
    print("Disjoint native lane neighborhoods:", native_lane())
    print("Certified warmup:", constants())
