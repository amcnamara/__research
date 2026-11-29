"""Check exact sampling laws, thermal perfection and edited cycle proposals."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from parity_scores_at_five_row_junctions import COLD
from sampling_plane_four_switch_words import (
    cycle_messages, cycle_modes, cycle_partition, edited_masses, exact_edited_ground,
    full_native, ground_mass, limited_ground_modes, petal_modes, petal_partition, petal_weights,
    plane_cycle, plane_petals, rejection_bound, triangle_rings,
)
from sparse_signed_clauses_for_regular_completion_loss import SwitchWireColors, native_activities


def ring_weight(g, mask, y):
    return prod((1+y)**(len(c)//4) + (1-y)**(len(c)//4) for c in g.rings(mask))


def cycle_laws():
    compared = histories = 0
    for m in range(3,9):
        g = plane_cycle(m)
        for y in (F(0), F(1,5), F(2,3), F(1)):
            r = (1-y)/(1+y)
            weights = [ring_weight(g,j,y) for j in range(1 << m)]
            assert sum(weights) == cycle_partition(m,y)
            by_spin = Counter()
            for word in range(1 << m):
                spins = [(word >> i) & 1 for i in range(m)]
                allowed = sum((a == b) << i for i,(a,b) in enumerate(zip(spins,spins[1:]+spins[:1])))
                subset = allowed
                while True:
                    by_spin[subset] += r**(2*word.bit_count())
                    histories += 1
                    if not subset:
                        break
                    subset = (subset-1) & allowed
            by_spin[(1 << m)-1] += 2*r**m
            assert all(by_spin[j]*(1+y)**(2*m) == w for j,w in enumerate(weights))
            for z in (F(1,3), F(1), F(3)):
                _, powers = cycle_messages(m,r,z)
                t = powers[m]
                assert t[0][0]+t[1][1]+2*(r*z)**m == sum(x*z**j.bit_count() for j,x in by_spin.items())
            compared += len(weights)
    return compared, histories


def joined_laws():
    checked = bounds = 0
    base = Counter()
    for l, other in triangle_rings():
        base[l] += 1 << (1+len(other))
    assert base == {2:12, 3:4, 4:8, 6:6}
    for count in range(1,5):
        g = plane_petals(count)
        ring_lists = []
        for mask in range(1 << g.m):
            rings = g.rings(mask)
            seam, = (c for c in rings if 0 in c)
            assert all(12*i in seam for i in range(count))
            parts = [triangle_rings()[(mask >> (3*i)) & 7] for i in range(count)]
            assert len(seam)//4 == sum(l for l,_ in parts) >= 2*count
            assert sorted(len(c)//4 for c in rings if 0 not in c) == sorted(l for _,ws in parts for l in ws)
            ring_lists.append([len(c)//4 for c in rings])
        for y in (F(0), F(1,7), F(1,2), F(1)):
            ps = petal_weights(y)
            total = 0
            for mask,rings in enumerate(ring_lists):
                score = prod((1+y)**l+(1-y)**l for l in rings)
                assert score == sum(prod(w[(mask>>(3*i)) & 7] for i in range(count)) for w in ps)
                normalized = score/(1 << len(rings))
                assert 1+comb(2*count,2)*y*y <= normalized <= ((1+y)**(2*g.m)+(1-y)**(2*g.m))/2
                total += score
                checked += 1
            assert total == petal_partition(count,y)
            bounds += len(ring_lists)
    return checked, bounds


def edited_laws():
    transitions = budgets = 0
    for m in range(3,14):
        moves,tail = divmod(m,6)
        n = m-tail
        masses = Counter()
        for word in range(1 << m):
            masses[word] += F(1, 2 << m)
            ones = [i for i in range(n) if word >> i & 1]
            h = min(moves,len(ones))
            probability = F(1, (2 << m)*comb(len(ones),h))
            for sites in combinations(ones,h):
                changed = word ^ sum(1 << i for i in sites)
                masses[changed] += probability
                transitions += 1
        assert all(masses[x] == edited_masses(m)[(x & ((1<<n)-1)).bit_count()] for x in masses)
        assert sum(masses.values()) == 1
        assert max(ground_mass(m,x.bit_count())/q for x,q in masses.items()) == rejection_bound(m)
        direct = sum(ground_mass(m,k)**2 * comb(m,k) for k in range(m+1))*(1 << m)
        assert direct == F(2**m*(5**m+15),(3**m+3)**2)
    for m in range(3,241):
        assert 1 <= rejection_bound(m) < 10
        budgets += 1
    return transitions, budgets


def marginal_moment():
    checked = 0
    for m in range(3,9):
        g = plane_cycle(m)
        for y in (F(1,10),F(1,3),F(1,2)):
            norm = cycle_partition(m,y)
            moment = 0
            for mask in range(1 << m):
                prefix = mask & ((1 << (m-m%6))-1)
                q = edited_masses(m)[prefix.bit_count()]
                moment += (ring_weight(g,mask,y)/norm)**2/q
                checked += 1
            u = 2*y/(1+y*y)
            z0 = cycle_partition(m,F(0))
            assert moment <= rejection_bound(m)*(1+y*y)**(2*m)*cycle_partition(m,u)*z0/norm**2
    p1 = F(3**225+3,cycle_partition(225,F(1,15)))
    p2 = F(3**900+3,cycle_partition(900,F(1,30)))
    w1 = F(2*15**100,petal_partition(100,F(1,100)))
    w2 = F(2*15**400,petal_partition(400,F(1,400)))
    assert F(5,100) < p2 < p1 < F(53,1000)
    assert F(61,1000) < w1 < w2 < F(63,1000)
    return checked, tuple(int(10**6*x) for x in (p1,p2,w1,w2))


def native_draws():
    rng = Random(8545)
    draws = rows = 0
    for geom, mode_draw, size in ((plane_cycle,cycle_modes,5), (plane_petals,petal_modes,3)):
        g = geom(size)
        wires = SwitchWireColors(g)
        for t,copies,anchor in product((COLD,F(1,2)),(1,2),(0,1)):
            y = native_activities(True,t)[0]**copies
            mask = mode_draw(size,y,rng)
            full = full_native(g,mask,t,copies,rng,anchor=anchor)
            actual = wires.rows*copies
            root,last,printed = print_native(actual,True)
            assert set(full) == set(range(1,last+1)) and full[root] == anchor
            assert all(full[v] == (mask >> e)&1 for e,v in wires.mode_names.items())
            word = sum(b << (i-1) for i,b in full.items())
            limits = literal_masks(row for block in printed for row in block)
            assert loss(limits,word) >= copies*wires.error_counts(full)[0]
            rows += len(limits)
            draws += 1
    for m in (6,13,60):
        for _ in range(20):
            assert 0 <= exact_edited_ground(m,rng) < 1 << m
            assert 0 <= limited_ground_modes(m,rng) < 1 << m
    return draws, rows


if __name__ == "__main__":
    print("cycle masks, independent spin/subset histories",cycle_laws())
    print("joined masks and sharp seam bounds",joined_laws())
    print("fair-mask edits, exact likelihood envelopes",edited_laws())
    print("finite thermal moments, critical probabilities in millionths",marginal_moment())
    print("complete conditional native draws, physical rows",native_draws())
