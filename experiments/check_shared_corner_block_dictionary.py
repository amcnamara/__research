"""Check donor certificates and the native cost of covering all local old-variable patterns."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import encode
from covering_shared_corner_blocks import build_dictionary
from recombining_shared_corner_particles import CornerParticles
from shared_corners_at_a_matching_prefix import CornerCycle, source


def dictionaries():
    covered = absent = 0
    for g, length in ((3, 1), (5, 2), (6, 3)):
        cycle = CornerCycle(source([(0, 1)]*g, [j % 2 for j in range(g)]))
        bridges = list(range(g+1, 2*g+1))
        pool = []
        for fragment in product(range(4), repeat=length):
            word = {}
            for i, (p, v) in enumerate(zip(cycle.packets, bridges)):
                t, b = divmod(fragment[i % length], 2)
                word[p.terminal], word[v] = t, b
            pool.append(word)
        index = build_dictionary(CornerParticles(cycle, bridges, pool), length)
        assert index is not None
        assert build_dictionary(CornerParticles(cycle, bridges, pool[:-1]+pool[:1]), length) is None
        absent += 1
        for pattern in product(range(4), repeat=g):
            target = {}
            for i, p in enumerate(cycle.packets):
                target[p.terminal], target[bridges[i]] = divmod(pattern[i], 2)
                target[p.left] = int(pattern[i] == 3)
            original = dict(target)
            labels = index.donors_for(target)
            assert target == original
            assert max(1, sum(a != b for a, b in zip(labels, labels[1:]+labels[:1]))) <= len(index.blocks)
            for i, (p, v, donor) in enumerate(zip(cycle.packets, bridges, labels)):
                assert target[v] == pool[donor][v] and target[p.terminal] == pool[donor][p.terminal]
            covered += 1
    return covered, absent


def guard_chart(row, switch, word, helper):
    truths = [int(word[abs(lit)] == (lit > 0)) for lit in row]
    values = (1-switch, truths[0], helper), (1-helper, truths[1], truths[2])
    return tuple(encode([(1, 2, 3)], dict(enumerate(t, 1))) for t in values)


def changes(before, after):
    return (6*sum(b.bit_count()-a.bit_count() for a, b in zip(before, after)),
            6*sum((a^b).bit_count() for a, b in zip(before, after)))


def local_maps():
    rng = Random(41178)
    forward = healed = complete = 0
    for g in (3, 6, 12, 48):
        preferred = rng.choices((0, 1), k=g)
        cycle = CornerCycle(source([(0, 1)]*g, preferred))
        rows = cycle.ordered(False)[:2*g]
        for switch in (0, 1):
            for _ in range(110):
                n = rng.randrange(1, g+1)
                start = rng.randrange(g)
                area = [(start+j) % g for j in range(n)]
                names = {j+1 for j in area} | {g+j+1 for j in area}
                touched = [i for i, row in enumerate(rows) if names.intersection(map(abs, row))]
                assert len(touched) <= 2*n+6
                base = {v: rng.randrange(2) for v in range(1, 2*g+1)}
                helpers = rng.choices((0, 1), k=2*g)
                def jumps(old, new, reset):
                    # Toggling one forced tail entry per changed old name
                    # charges a preferred terminal and a false bridge.
                    odd = sum(int(new[j+1] == preferred[j])-int(old[j+1] == preferred[j])+
                              old[g+j+1]-new[g+j+1] for j in area)
                    distance = sum(old[v] != new[v] for v in names)
                    for i in touched:
                        row = rows[i]
                        h = int(switch and new[abs(row[0])] == (row[0] < 0)) if reset else helpers[i]
                        delta, sites = changes(guard_chart(row, switch, old, helpers[i]),
                                               guard_chart(row, switch, new, h))
                        odd += delta
                        distance += sites
                    return odd, distance
                new = base | {v: rng.randrange(2) for v in names}
                change, sites = jumps(base, new, True)
                assert change <= 2*n+24*switch*len(touched) and sites <= 98*n+288
                forward += 1
                rare, common = dict(base), dict(base)
                for j in area:
                    rare[j+1], common[j+1] = preferred[j], 1-preferred[j]
                    rare[g+j+1], common[g+j+1] = 0, 1
                change, sites = jumps(rare, common, False)
                assert -change >= 2*n+48*switch*max(0, n-3) and sites <= 98*n+288
                if n == g and switch:
                    assert -change == 50*g
                    complete += 1
                healed += 1
    return forward, healed, complete


def homogeneous_masses():
    totals = 0
    for g in (3, 4):
        preferred = [j % 2 for j in range(g)]
        cycle = CornerCycle(source([(0, 1)]*g, preferred))
        rows = cycle.ordered(False)[:2*g]
        for switch in (0, 1):
            supports = []
            for rare in (False, True):
                word = {j+1: t if rare else 1-t for j, t in enumerate(preferred)}
                word.update({g+j+1: int(not rare) for j in range(g)})
                hist = Counter()
                for hs in product((0, 1), repeat=2*g):
                    score = 2*g*rare
                    for row, h in zip(rows, hs):
                        score += 6*sum(v.bit_count() for v in guard_chart(row, switch, word, h))
                    hist[score] += 1
                supports.append(hist)
            for q in (F(1, 2), F(2, 5), F(3, 7)):
                common, rare = (sum(v*q**h for h, v in hist.items()) for hist in supports)
                expected = q**(50*g) if switch else q**(2*g)*((1+q**24)/2)**(2*g)
                assert rare/common == expected
                totals += 1
    return totals


if __name__ == "__main__":
    print("Certified old words and incomplete donor dictionaries", dictionaries(), flush=True)
    print("Native block resets, rare-to-common changes and exact whole-cycle gains", local_maps(), flush=True)
    print("Exact signed full-fiber ratios after summing the early helpers", homogeneous_masses(), flush=True)
