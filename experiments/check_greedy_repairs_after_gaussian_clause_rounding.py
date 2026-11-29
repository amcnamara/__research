"""Regular Gaussian prices, fair priority recursion and literal source/print repairs."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from random import Random

from certifying_gaussian_flip_gains_on_signed_triples import (
    PROBABILITY, absolute_difference, binomial_masses, boundary_occupancy, gain_interval,
    greedy_floor, shell_moments,
)
from check_gaussian_witnesses_on_signed_ordinary_triples import price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import SignedShellFilter, lift_named_word, loss
from greedy_repairs_after_gaussian_clause_rounding import GreedyClauseRepair, flip_gains, passing_printed_word


def gaussian_prices():
    for d, k in ((109, 54), (110, 55), (111, 55)):
        low, high = gain_interval(d, k)
        assert F(9,25) < low < high < F(2,5) < F(613,1000)
        assert greedy_floor(d, F(47,2000))
        print("D, split, gain interval:", d, k, int(low*10**6)/10**6, (int(high*10**6)+1)/10**6)
        left, right = boundary_occupancy(d)
        assert left > F(47,2000)
        if d == 111:
            assert right < F(24,1000)
        print("Depth-20 occupation:", d, int(left*10**6)/10**6, (int(right*10**6)+1)/10**6)
    assert price(110, 128)[1] < F(93964, 10**6)
    repaired = F(93964,10**6)-F(3*47*9,2000*25*110)
    assert F(3,32)-repaired > F(1,65536)+F(1,1<<28)
    assert F(3,32)-(repaired+(F(1,2)-repaired)/65536) > F(1,131072)+F(1,1<<28)
    assert price(111, 128)[0] > F(94098, 10**6)
    q = 222
    assert (1-3*F(24,1000))**(q-3)*(q-2)**3 < 1
    assert F(q**640,factorial(641)) < F(1,1<<40)
    assert F(94098,10**6)-F(3,111)*F(241,10000)*F(2,5) > F(3,32)+F(1,16384)


def finite_binomials():
    count = 0
    for k, n in product(range(6), repeat=2):
        for a, b in product((1, PROBABILITY//3, PROBABILITY-1), repeat=2):
            mass = sum(x*y*abs(i-j) for i,x in enumerate(binomial_masses(k,a))
                       for j,y in enumerate(binomial_masses(n,b)))
            assert absolute_difference(k,n,a,b) == mass
            count += 1
    # Conditional on the counts of ++ and -- pairs, the assignment of
    # center signs is exchangeable. Check every finite population at D <= 15.
    for d in range(1,16):
        for pos in range(d+1):
            for neg in range(d+1-pos):
                active = pos+neg
                values = []
                for k in range(d+1):
                    val = sum(comb(active, j)*comb(d-active, k-j)*abs(j-neg)
                              for j in range(max(0,k-d+active), min(active,k)+1))
                    values.append(F(val, comb(d,k)))
                assert all(a+c >= 2*b for a,b,c in zip(values, values[1:], values[2:]))
                count += 1
    return count


def triangle_ball(degree, depth):
    rows = []
    frontier, next_name = [1], 2
    for level in range(depth):
        children = []
        for v in frontier:
            for _ in range(degree-int(level>0)):
                u, w = next_name, next_name+1
                next_name += 2
                rows.append((v,u,w))
                children.extend((u,w))
        frontier = children
    return tuple(rows)


def product_poly(a, b):
    result = [F()]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def power_poly(poly, power):
    result = [F(1)]
    for _ in range(power):
        result = product_poly(result, poly)
    return result


def finite_greedy_trees():
    tested = 0
    for degree, depth in ((2,1), (2,2), (3,1), (4,1)):
        rows = triangle_ball(degree, depth)
        neighbors = {}
        for row in rows:
            for v in row:
                neighbors[v] = neighbors.get(v,0) | sum(1 << (w-1) for w in row)

        @cache
        def fair_priorities(mask):
            if not mask & 1:
                return F()
            result = F(1)
            for v, closed in neighbors.items():
                if v != 1 and mask >> (v-1) & 1:
                    result += fair_priorities(mask & ~closed)
            return result/mask.bit_count()

        vacancy = [F(1), F(-1)]
        for _ in range(1, depth):
            density = power_poly(vacancy, 2*(degree-1))
            vacancy = [F(1)]+[-v/(i+1) for i,v in enumerate(density)]
        density = power_poly(vacancy, 2*degree)
        root = sum(v/(i+1) for i,v in enumerate(density))
        assert fair_priorities((1<<len(neighbors))-1) == root
        tested += fair_priorities.cache_info().currsize
    return tested


def explicit_covariances():
    count = 0
    # The chosen three sites are the root, an adjacent site and one in a
    # different root clause. No artificial labels are needed on their support.
    for degree, radius in ((3,2),(3,3),(4,2)):
        rows = triangle_ball(degree, radius+1)
        model = SignedShellFilter(rows, degree, radius)
        columns = {v: model.coefficients(v) for v in (1,2,3,4)}
        rho, tau = shell_moments(degree, radius)
        for v, w in combinations(columns,2):
            a,b = columns[v], columns[w]
            variance = sum(x*x for x in a.values())
            cov = F(sum(x*b.get(s,0) for s,x in a.items()), variance)
            lo, hi = tau if (v,w) in ((2,4),(3,4)) else rho
            assert lo-F(1,1<<34) < cov < hi+F(1,1<<34)
            count += 1
    return count


def literal_repairs():
    rng = Random(621203)
    checked = rescued = 0
    rows = triangle_ball(3,1)
    for _ in range(16):
        signed = [tuple(v*rng.choice((-1,1)) for v in row) for row in rows]
        repair = GreedyClauseRepair(signed, 3)
        for bits in product((0,1), repeat=7):
            word = dict(enumerate(bits,1))
            base = loss(signed, word)
            gains = flip_gains(signed, word)
            for v,g in gains.items():
                changed = {**word, v: 1-word[v]}
                assert g == base-loss(signed, changed)
                checked += 1
            selected = repair.independent_sites(rng)
            assert all(len(selected.intersection(map(abs,row))) <= 1 for row in signed)
            actual = repair.improve(word, selected)
            assert loss(signed, actual) == base-sum(max(gains[v],0) for v in selected)
            rescued += 32*base >= 3*len(signed) > 32*loss(signed,actual)
            checked += 1
    assert rescued > 0
    return checked, rescued


def native_outputs():
    rng = Random(70119)
    raw_rows = tuple((rng.choice((-1,1)), (2*i+2)*rng.choice((-1,1)),
                      (2*i+3)*rng.choice((-1,1))) for i in range(110))
    repair = GreedyClauseRepair(raw_rows)
    assert not repair.deficits[1] and len(repair.neighbors[1]) == 220
    word = repair.passing(rng, 12)
    assert word is not None and 32*literal_score(raw_rows,word) < 3*len(raw_rows)
    checks = 0
    for decorated in (False, True):
        printed = [r for block in print_native(raw_rows, decorated)[2] for r in block]
        full = lift_named_word(raw_rows,word,decorated)
        assert literal_score(printed,full) == literal_score(raw_rows,word)
        shuffled, _ = transformed(printed,rng)
        answer = passing_printed_word(shuffled,rng,12)
        assert answer is not None and 32*literal_score(shuffled,answer) < 3*len(raw_rows)
        checks += 2*len(printed)
    core = ((1,2,3),(-1,-4,-5),(1,6,-7))
    for b in (0,1):
        assert loss(core,dict.fromkeys(range(1,8),b)) >= 1
    assert loss(core,GreedyClauseRepair(core,3).deterministic(radius=2)) == 0
    for decorated in (False,True):
        printed = [r for block in print_native(core,decorated)[2] for r in block]
        shuffled, _ = transformed(printed,rng)
        answer = passing_printed_word(shuffled, deterministic=True)
        assert answer is not None and literal_score(shuffled,answer) == 0
        checks += len(printed)
    signs = [s for s in product((-1,1),repeat=3) if 0 < s.count(1) < 3]
    base = signs*18 + [s for s in signs if s.count(1)==1]
    assert len(base)==111 and all(sum(s[j]>0 for s in base)==55 for j in range(3))
    rows = [tuple(v*spin for v,spin in enumerate(s,1)) for s in base]
    perfect = {1:1, 2:1, 3:1}
    for decorated in (False,True):
        printed = [r for block in print_native(rows,decorated)[2] for r in block]
        assert literal_score(printed,lift_named_word(rows,perfect,decorated)) == 0
        checks += len(printed)
    return len(raw_rows), checks


if __name__ == "__main__":
    gaussian_prices()
    print("Binomial and convex split checks:", finite_binomials())
    print("Literal greedy priority states:", finite_greedy_trees())
    print("Direct shell correlations:", explicit_covariances())
    print("Old loss and independent gain checks:", literal_repairs())
    print("Maximum-degree star and printed row scores:", native_outputs())
