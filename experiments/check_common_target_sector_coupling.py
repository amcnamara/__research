"""Exact finite checks of shared-target annealed sector maps and their live-image cost."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm, prod
from random import Random

from common_target_sector_coupling import forward_block, sector_from_past
from correcting_failed_three_scope_paths import CorrectedPathWinding, exchange_steps
from parity_scores_at_five_row_junctions import thermal_table


def bridge_acceptance():
    # Sum both oriented accepted path weights before normalization, with one actual exterior bit.
    cases = []
    for endpoints in (((1,2),(2,1)), ((2,2),(4,1))):
        tables = [[((0,), {(0,):F(a), (1,):F(b)})] for a,b in endpoints]
        pairs = [(left,right) for _,_,left,right in exchange_steps(*tables)]
        steps = [(right,left) for _,_,right,left in exchange_steps(*tables,reverse=True)]
        assert pairs == [(a,b) for b,a in reversed(steps)] and len(pairs) == 16
        leaves = [(1,1)]
        denom_f = denom_r = 1
        second = F(1)
        for left,right in pairs:
            scale = lcm(*(p.denominator for t in (left,right) for p in t.values()))
            a,b = [[int(scale*t[(i,)]) for i in (0,1)] for t in (left,right)]
            leaves = [(old*a[i], new*b[i]) for old,new in leaves for i in (0,1)]
            denom_f *= sum(a)
            denom_r *= sum(b)
            second *= sum(F(v*v,u) for u,v in zip(a,b))*sum(a)/sum(b)**2
        assert sum(a for a,b in leaves) == denom_f and sum(b for a,b in leaves) == denom_r
        common = sum(min(a,b) for a,b in leaves)
        forward,reverse = F(common,denom_f), F(common,denom_r)
        za,zb = map(sum,endpoints)
        assert za*forward == zb*reverse and max(forward,reverse) >= F(7,8)
        assert second == sum(F(b*b,a) for a,b in leaves)*denom_f/denom_r**2
        assert 1 < second <= (1+F(9,16**2))**16 < 2
        cases.append((len(leaves), forward, reverse))
    return cases


def map_law(masses):
    n = len(masses)
    result = Counter()
    for target in range(n):
        sources = [i for i in range(n) if i != target]
        rates = [F(1+(i+target)%3,16)*min(1,F(masses[target],masses[i])) for i in sources]
        for moves in product((0,1), repeat=n-1):
            image = list(range(n))
            for i,move in zip(sources,moves):
                if move:
                    image[i] = target
            result[tuple(image)] += prod(p if move else 1-p for p,move in zip(rates,moves))/n
    assert sum(result.values()) == 1
    return result


def exact_map_controls():
    drift = fixed = 0
    for weights in ((2,5),(2,3,5),(7,1,7,4),(4,3,7,1,5)):
        n = len(weights)
        maps = map_law(weights)
        transition = [[sum(p for image,p in maps.items() if image[i]==j) for j in range(n)] for i in range(n)]
        for i,j in product(range(n),repeat=2):
            assert weights[i]*transition[i][j] == weights[j]*transition[j][i]
        for b in range(2,n+1):
            for active in combinations(range(n),b):
                decrease = sum(p*(b-len({image[i] for i in active})) for image,p in maps.items())
                assert decrease >= F(b*(b-1),32*n)
                drift += 1
        if n <= 3:
            # Exact law of the two-step block, including the stopping rule for its past.
            block = Counter()
            for (old,p),(new,q) in product(maps.items(),repeat=2):
                block[tuple(new[i] for i in old)] += p*q
            constant = [block[(j,)*n] for j in range(n)]
            assert 0 < sum(constant) < 1
            # The renewal equation has a unique solution: the nonconstant kernel
            # has every row sum equal to 1 - P(constant block).
            for j in range(n):
                continued = sum(p*sum(w for i,w in enumerate(weights) if image[i]==j)
                                for image,p in block.items() if len(set(image))>1)
                assert weights[j] == sum(weights)*constant[j]+continued
            fixed += len(block)
    return drift,fixed


class TargetTape:
    def __init__(self, n, tape):
        self.n, self.tape, self.step = n, tape, -1

    def randrange(self, stop):
        assert stop == self.n
        self.step += 1
        return self.tape[self.step][0]

    def accepts(self, source, target):
        prescribed, sources = self.tape[self.step]
        assert source != target == prescribed
        return bool(sources >> source & 1)


def lazy_controls():
    rng = Random(6141)
    cases = calls = 0
    for n in (2,3,5):
        maps = [(j,s) for j in range(n) for s in range(1<<n) if not s >> j & 1]
        tapes = (product(maps, repeat=3 if n==2 else 2) if n<=3 else
                 [tuple(rng.choice(maps) for _ in range(21)) for _ in range(80)])
        for tape in tapes:
            dense = tuple(range(n))
            needed = set()
            for step,(j,move) in enumerate(tape):
                needed.update((step,i,j) for i in dense if i != j)
                dense = tuple(j if move >> i & 1 else i for i in dense)
            targets = TargetTape(n,tape)
            actual = []
            def accept(i,j):
                actual.append((targets.step,i,j))
                return targets.accepts(i,j)
            assert forward_block(n,len(tape),accept,targets) == dense
            assert targets.step+1 == len(tape) and len(actual)==len(needed) and set(actual)==needed
            calls += len(actual)
            cases += 1
    # The newest image is (0,2,2); an older block coalesces at 0 first and then
    # moves to 1. Applying the saved newest map to that 1 must give 2.
    n = 3
    for block_length, options in ((64*n, {}), (14, {"favorable_rate": F(7,8)})):
        tape = [(2,1<<1), (0,6)] + [(1,5)]*(block_length-1)
        targets = TargetTape(n,tape)
        assert sector_from_past(n,targets.accepts,targets,**options) == 2
        assert targets.step+1 == len(tape)
    return cases,calls


def binary_table_cost():
    # One positive unary exterior factor per sector bit, with rows (8,24) and (3,1).
    assert F(3+1,8+24) == F(1,8)
    layers = 0
    for m in (12,24,48,96,192,256):
        count = 1 << m
        ns = [comb(m,j) for j in range(m+1)]
        assert sum(ns) == count and sum(F(c,8**j) for j,c in enumerate(ns))/count == F(9,16)**m
        lower = 0
        for j in range((m+3)//4, m//3+1):
            size = ns[j]
            move = (sum(ns[:j+1])-1 + sum(F(ns[l],8**(l-j)) for l in range(j+1,m+1)))/count
            assert 0 < move < F(3*size,count)
            last = count//(6*size)
            assert 1-last*move >= F(1,2)
            lower += F(size*(last+1),2)
            layers += 1
        # Subtract at most one skipped target on each of the first M calls.
        if m>=192:
            assert lower-count >= F(count*m,600)
    return layers


def literal_sector_masses():
    def label_on(raw, sites):
        return sum(((raw >> (v-1)) & 1) << i for i,v in enumerate(sites))

    rows = ((1,2,-3),(1,2,-3),(1,-2,3),(-3,4,5),(-3,-4,5),(-3,-4,5),
            (-5,6,-7),(-5,-6,-7),(5,6,-7))
    checks = 0
    for decorated in (False,True):
        center = ((3,4,5),)
        law = CorrectedPathWinding(rows,decorated,centers=center)
        assert len(law.failed)==1
        internal = law.failed[0].internal
        hs = thermal_table(decorated)
        true = [F(0)]*4
        default = [F(0)]*law.sectors
        for raw in range(128):
            mass = prod(hs[sum(((raw>>(abs(v)-1))&1)^(v<0) for v in row)] for row in rows)
            true[label_on(raw,internal)] += mass
            default[label_on(raw,law.sector_sites)] += mass
        anchor_and_pads = 1 << (len(rows)+1)
        for i,mass in enumerate(default):
            z = law.sector_law(i).relative_partition(F(1,2),F(1,2))
            assert z*law.full_scale() == mass*anchor_and_pads
        # Test the four two-pin sectors regardless of how the default cover labels them.
        sectors = []
        for i in range(4):
            pins = {v:(i>>j)&1 for j,v in enumerate(internal)}
            fixed = CorrectedPathWinding(rows,decorated,pins=pins,centers=center)
            assert fixed.sectors==1
            z = fixed.relative_partition(F(1,2),F(1,2))
            assert z == true[i]*anchor_and_pads
            sectors.append(z)
        for i,j in product(range(4),repeat=2):
            assert true[i]*min(1,sectors[j]/sectors[i]) == true[j]*min(1,sectors[i]/sectors[j])
            checks += 1
    return checks


if __name__ == "__main__":
    paths = bridge_acceptance()
    print("Exact oriented bridge atoms and favorable mean acceptances:",
          [(count,max(forward,reverse)) for count,forward,reverse in paths])
    print("Live-set drift and two-step map masses:",exact_map_controls())
    print("Dense/lazy tapes and distinct arrow calls:",lazy_controls())
    print("Binary-table residence layers and native sector detailed-balance pairs:",
          binary_table_cost(),literal_sector_masses())
