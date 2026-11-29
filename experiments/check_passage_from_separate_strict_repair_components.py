"""Compare the marked-clock polynomials with the exact uniform-jump law on printed clauses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from affine_product_side_search import solve_rows
from odd_bases_on_signed_source_clauses import odd_equation
from passage_from_separate_strict_repair_components import ComponentPassage, enter_clock, movable_components
from signed_literal_votes_on_matching_error_sources import MajorityParityRepair
from spectral_repair_on_unsubdivided_vote_layers import balanced_rows
from spectral_starts_on_switched_matching_sources import SignedPairStart


class ReceivedPrint:
    """The same named incidence / literal interface with heterogeneous site degrees."""
    syndrome = MajorityParityRepair.syndrome
    ordinary_loss = MajorityParityRepair.ordinary_loss

    def __init__(self, rows):
        self.rows = tuple(rows)
        self.size = len(rows)
        largest = max(abs(v) for row in rows for v in row)
        self.names = tuple(range(1,largest+1))
        self.incidences = [0]*largest
        self.satisfied = [[0,0] for _ in self.names]
        equations = []
        self.right = 0
        for j,row in enumerate(rows):
            scope, rhs = odd_equation(row)
            equations.append((scope,0))
            self.right |= rhs << j
            for v in row:
                self.incidences[abs(v)-1] |= 1 << j
                self.satisfied[abs(v)-1][int(v>0)] |= 1 << j
        _, basis = solve_rows(equations,largest)
        a,b = [v for v in basis if v]
        self.shifts = (0,a,b,a^b)


def fork_ring(k):
    if k < 2:
        raise ValueError("the two cyclic links require distinct cells")
    def signed(scope, mask):
        return tuple(-v if mask>>j&1 else v for j,v in enumerate(scope))
    rows = []
    for i in range(k):
        a,b,c,u,v = range(5*i+1,5*i+6)
        aa,bb = 5*((i+1)%k)+1, 5*((i+1)%k)+2
        rows.extend([signed((u,v,c),3), signed((u,b,c),0), signed((a,v,c),3)])
        for mask,count in ((0,6),(3,7),(5,8),(6,8),(7,30)):
            rows.extend([signed((a,b,c),mask)]*count)
        rows.extend([signed((a,bb,c),7), signed((aa,b,c),7)])
    rows.append(signed((1,2,3),7))
    return ReceivedPrint(rows)


def direct(repair, word):
    frontier = {word: F(1)}
    counts = {}
    visited = entries = 0
    success = F(0)
    clean = {word: F(1)}
    for h in range(repair.size+1):
        mass = F(0)
        after = Counter()
        unhit = Counter()
        for state, p in frontier.items():
            visited += 1
            passing = any(32*repair.ordinary_loss(state^g)<3*repair.size for g in repair.shifts)
            if passing:
                mass += p
                success += clean.get(state,0)
            old = repair.syndrome(state).bit_count()
            sites = [i for i in range(len(repair.names))
                     if repair.syndrome(state^(1<<i)).bit_count()<old]
            entries += len(sites)
            for i in sites:
                target = state^(1<<i)
                after[target] += p/len(sites)
                if not passing:
                    unhit[target] += clean.get(state,0)/len(sites)
        if mass:
            counts[h] = mass
        if not after:
            return counts, success, visited, entries
        frontier, clean = after, unhit
    raise AssertionError("strict parity cost must fall at every jump")


def small_graphs():
    rng = Random(1732)
    states = transitions = comparisons = sampled = 0
    for _ in range(6):
        rows = [tuple(v if rng.randrange(2) else -v for v in triple)
                for triple in product((1,2),(3,4),(5,6))]
        repair = MajorityParityRepair(rows)
        for word in range(64):
            planner = ComponentPassage(repair,word)
            recorded = planner.masses(word)
            exact, hit, seen, edges = direct(repair,word)
            assert recorded == exact
            assert hit <= sum(recorded.values()) <= len(recorded)*hit
            if word%11 == 0:
                path = planner.passing_path(rng)
                assert bool(path) == bool(hit)
                if path is not None:
                    assert planner.multiplicity(path) >= 1
                    assert all(repair.syndrome(a).bit_count()>repair.syndrome(b).bit_count()
                               and (a^b).bit_count()==1 for a,b in zip(path,path[1:]))
                    sampled += 1
            comparisons += 1
            states += seen
            transitions += edges
    return comparisons, states, transitions, sampled


def multiple_visits():
    rng = Random(333)
    tested = multiple = estimates = 0
    for seed in range(3):
        rows = [tuple(v if rng.randrange(2) else -v for v in triple)
                for triple in product((1,2),(3,4),(5,6))]
        repair = MajorityParityRepair(rows)
        for start in range(0,64,3):
            planner = ComponentPassage(repair,start)
            masses = planner.masses(start)
            if len(masses)<2:
                continue
            z = sum(masses.values())
            if estimates<4:
                exact_hit = direct(repair,start)[1]
                measured = planner.estimate(F(1,3),F(1,10),rng)
                assert 2*exact_hit/3 <= measured <= 4*exact_hit/3
                estimates += 1
            def walk(path, honest):
                nonlocal tested, multiple
                choices = planner._next(path[-1],range(len(repair.names)))
                if choices:
                    for y in choices:
                        walk([*path,y],honest/len(choices))
                    return
                h = planner.multiplicity(path)
                biased = F(0)
                for j, state in enumerate(path):
                    if not planner.multiplicity([state]):
                        continue
                    p = masses[j]/z
                    for i, (x,y) in enumerate(zip(path,path[1:])):
                        options = planner._next(x,range(len(repair.names)))
                        if i<j:
                            weights = [planner.masses(w).get(j-i-1,F(0)) for w in options]
                            p *= weights[options.index(y)]/sum(weights)
                        else:
                            p /= len(options)
                    biased += p
                assert biased == h*honest/z
                tested += 1
                multiple += h>1
            walk([start],F(1))
    assert multiple>0
    return tested, multiple, estimates


def tie_pairs():
    side = 4
    rows = [(i,side+j,2*side+(i+j)%side) for i in range(side) for j in range(side)]
    masks = [sum(1<<v for v in row) for row in rows]
    sites = range(3*side)
    inc = [sum(1<<j for j,row in enumerate(rows) if v in row) for v in sites]
    right = Random(337).getrandbits(len(rows))
    checks = subsets = 0
    for word in range(1 << len(sites)):
        failed = sum((((word&row).bit_count()^(right>>j))&1)<<j for j,row in enumerate(masks))
        tied = {v for v in sites if 2*(failed&inc[v]).bit_count()==side}
        pairs = [(v,w) for v,w in combinations(tied,2) if inc[v]&inc[w]&~failed]
        occupied = 0
        chosen = []
        for v,w in pairs:
            delta = inc[v]^inc[w]
            assert (failed^delta).bit_count()==failed.bit_count()-2
            checks += 1
            if not occupied&(inc[v]|inc[w]):
                chosen.append(delta)
                occupied |= inc[v]|inc[w]
        for selection in range(1<<len(chosen)):
            new = failed
            for i,delta in enumerate(chosen):
                if selection>>i&1:
                    new ^= delta
            assert new.bit_count()==failed.bit_count()-2*selection.bit_count()
            subsets += 1
    return checks, subsets


def low_activity_on_ordinary_inputs():
    results = []
    for side in (8,16,32,64):
        rows, _ = balanced_rows(side,1,319)
        model = SignedPairStart(rows,Random(1))
        repair = model.repair
        starts = {min(w^g for g in repair.shifts) for mask in (None,*range(8))
                  for centered in (False,True) for _,d in model.directions(mask,centered)
                  for w in model.starts(d)}
        positive = passed = stopped = largest = 0
        for start in starts:
            for word, _, losses in repair.visits(Random(511),start):
                if 32*min(losses)<3*len(rows):
                    passed += 1
                    break
                failed = repair.syndrome(word)
                legal = sum(2*(failed&hits).bit_count()>repair.degree for hits in repair.incidences)
                if legal<=max(2,side//16):
                    comps = movable_components(repair,word)
                    largest = max(largest,max(map(len,comps),default=0))
                    positive += legal>0
                    stopped += 1
                    break
        assert len(starts) == passed+stopped == 38 and largest == 3*side
        results.append((side, passed, stopped, positive, largest))
    return results


def rare_ring():
    results = []
    for k in (2,3,5,8,12,18):
        repair = fork_ring(k)
        planner = ComponentPassage(repair,0,width=2)
        assert len(repair.rows) == 64*k+1 and len(planner.components)==k
        assert all(len(comp)==2 for comp in planner.components)
        perfect = sum(1<<(5*i+j) for i in range(k) for j in (0,3))
        assert repair.ordinary_loss(perfect)==0
        assert min(repair.ordinary_loss(g) for g in repair.shifts)==7*k
        masses = planner.masses(0)
        assert masses == {k:F(1,2**k)}
        assert planner.estimate(F(1,3), F(1,10), Random(k)) == F(1,2**k)
        if k <= 5:
            assert direct(repair,0)[:2] == (masses,F(1,2**k))
            for seed in range(4):
                path = planner.passing_path(Random(seed))
                assert path is not None and len(path)==k+1 and planner.multiplicity(path)==1
                assert repair.ordinary_loss(path[-1])==6*k
                assert all((path[-1]>>(5*i+3))&1 for i in range(k))
        results.append((k, len(repair.rows), str(masses[k])))
    return results


if __name__ == "__main__":
    assert enter_clock(3,2,3) == {(3,3):F(1,3)}
    print("signed starts, exact visited states, directed moves, conditioned paths", small_graphs(), flush=True)
    print("marked path identities, paths with repeated visits and relative estimates", multiple_visits(), flush=True)
    print("correct-row tie pairs and isolated paired-move subsets", tie_pairs(), flush=True)
    print("forks, printed clauses and eventual uniform passing probabilities", rare_ring(), flush=True)
    print("ordinary width, early passes, low-activity visits, positive legal counts, max component",
          low_activity_on_ordinary_inputs(), flush=True)
