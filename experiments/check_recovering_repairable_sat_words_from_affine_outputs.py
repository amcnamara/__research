"""Compare complete-chart overwrite certificates to exhaustive subflats and original native words."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_four_terminals_for_pinned_plane_matchings import prism_source
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms, solution_words
from dense_affine_conditioning import Chart, all_flats
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from pairing_guards_by_private_right_flips import linear_basis
from recovering_repairable_sat_words_from_affine_outputs import AffineRepairSearch, FixedRepair, cubic_occurrence_search
from regular_completions_on_half_clique_permissions import half_set_from_color


def literal_good(engine,x):
    return all(x & mask != value for mask,value,_,_ in engine.events)


def edit_masks(engine,allowance):
    for count in range(min(allowance,len(engine.blocks))+1):
        for chosen in combinations(engine.blocks,count):
            mask = sum(block for _,_,block in chosen)
            for symbols in product(*(range(1<<width) for _,width,_ in chosen)):
                yield mask,sum(s<<block[0] for block,s in zip(chosen,symbols))


def good_after(engine,repair,allowance,solutions):
    def accepts(z):
        y = repair.apply(z)
        return any(not ((x^y)&repair.locked)
                   and sum(bool((x^y)&block) for _,_,block in engine.blocks) <= allowance
                   for x in solutions)
    return {z for z in repair.chart.points() if accepts(z)}


def exhaustive_certificates():
    rng = Random(303397)
    counts = Counter()
    for n in (3,4):
        flats = sorted(all_flats(n),key=lambda s:(len(s),sorted(s)))
        for trial in range(130):
            feasible_flats = [f for f in flats if len(f)>=2**(trial%3)]
            original = rng.choice(feasible_flats)
            offset = min(original)
            chart = Chart(offset,tuple(linear_basis(x^offset for x in original).values()))
            subsets = [f for f in flats if f <= original]
            widths = [1]*n if trial%2 == 0 else [2]+[1]*(n-2)
            corners = []
            for _ in range(1+rng.randrange(10)):
                k = rng.randint(1,min(n,3))
                mask = sum(1<<i for i in rng.sample(range(n),k))
                corners.append((mask,rng.getrandbits(n)&mask))
            engine = AffineRepairSearch(widths,corners)
            solutions = {x for x in range(1<<n) if all(x&mask != val for mask,val in corners)}
            for h in range(3):
                best = 0
                for mask,value in edit_masks(engine,h):
                    accepted = {x for x in original if ((x & ~mask)|value) in solutions}
                    best = max(best,max((len(f) for f in subsets if f <= accepted),default=0))
                    counts["independent fixed-editor optimizations"] += 1
                clean = FixedRepair(chart,0,0)
                repairable = good_after(engine,clean,h,solutions)
                rho = F(len(repairable),len(original))
                found,_,codim = engine.minimum(chart,h,rho or 1)
                assert bool(found) == bool(best) == bool(rho)
                if found:
                    assert len(found.chart.points()) == best == len(original)>>codim
                    assert found.chart.points() <= original
                    assert all(found.apply(z) in solutions for z in found.chart.points())
                    assert sum(bool(found.locked & block) for _,_,block in engine.blocks) <= h
                    assert not codim or engine.fixed(chart,h,codim-1)[0] is None
                counts["exhaustive minimum codimensions"] += 1
                if trial%4:
                    mask,val = rng.choice(list(edit_masks(engine,1)))
                    clean = FixedRepair(chart,mask,val)
                event,bad,halves = engine.first_reachable(clean)
                good = good_after(engine,clean,h,solutions)
                if not event or not good:
                    continue
                p = F(len(good),len(original))
                bad_mass = F(len(good & bad.points()),len(bad.points()))
                s = F(len(bad.points()),len(original))
                if halves:
                    densities = [F(len(good & half.points()),len(half.points())) for half in halves]
                    assert (1-s)*sum(densities)/len(densities)+s*bad_mass == p
                    if bad_mass < p/2:
                        assert max(densities) >= p*(1-s/2)/(1-s)
                    counts["avoiding-hyperplane density identities"] += 1
                if bad_mass:
                    mask,val,touched = event
                    choices = []
                    for start,width,block in touched:
                        if clean.locked & block:
                            continue
                        for sym in range(1<<width):
                            b = sym<<start
                            if (b^val) & mask & block:
                                nxt = FixedRepair(bad,clean.locked|block,clean.values|b)
                                choices.append(good_after(engine,nxt,h-1,solutions))
                    assert h>0 and choices and good & bad.points() <= set.union(*choices)
                    assert max(map(len,choices))*engine.fanout >= len(good & bad.points())
                    counts["true repair-branch covers"] += 1
    return counts


def sharp_and_high_degree():
    counts = Counter()
    for h in range(5):
        for ell in range(5):
            n = 2*h+ell
            rows = tuple(3<<(2*i) for i in range(h))+tuple(1<<(2*h+i) for i in range(ell))
            chart = Chart(sum(1<<(2*i) for i in range(h)),rows)
            engine = AffineRepairSearch([1]*n,[(1<<i,1<<i) for i in range(n)])
            raw = chart.points()
            rho = F(sum(x.bit_count() <= h for x in raw),len(raw))
            assert rho == F(1,1<<ell)
            found,_,d = engine.minimum(chart,h,rho)
            assert found and d==h+ell and {found.apply(z) for z in found.chart.points()} == {0}
            counts["sharp h plus log-density endpoints"] += 1
    for size in (1,3,23,97):
        # With hub zero, each pair of leaves fails exactly one proper ternary test.
        # A single fixed hub write makes all 4*size tests true on the whole original chart.
        n = 1+2*size
        chart = Chart(0,tuple(1<<i for i in range(1,n)))
        corners = [((3<<(1+2*j))|1,b<<(1+2*j)) for j in range(size) for b in range(4)]
        engine = AffineRepairSearch([1]*n,corners)
        found,_,d = engine.minimum(chart,1,1)
        assert found and d==0 and found.locked == found.values == 1
        for z in (0,(1<<n)-2,sum(1<<(2*j+1) for j in range(size))):
            assert sum(z&mask == val for mask,val in corners)==size and literal_good(engine,found.apply(z))
        counts["proper high-degree clauses"] += len(corners)
    # A replacement can invalidate a constraint previously unreachable on the chart.
    inconsistent = AffineRepairSearch([1],[(1,1),(1,0)])
    assert inconsistent.minimum(Chart(0,()),1,1)[0] is None
    return counts


def projected_cubic_outputs():
    rng = Random(303398)
    counts = Counter()
    local = [w for w in solution_words(prism_source(6)) if not w & 1]
    for count in (1,2,7,24):
        rows = joined_prisms(count)
        compiled,engine = cubic_occurrence_search(rows)
        raw = compiled.repeated(sum(local[0]<<(6*i) for i in range(count)))
        directions = tuple(compiled.repeated((local[0]^local[1])<<(6*i)) for i in range(count))
        for h in (0,1):
            # Flip one always-fair physical site of the first cell in all words.
            # An unedited word then has a zero or a doubleton at that clause for both control values.
            flipped = directions[0] & -directions[0] if h else 0
            original = Chart(raw^flipped,directions)
            found,_,codim = engine.minimum(original,h,1)
            assert found and codim==h and len(found.chart.directions) == count-h
            cand = found.apply(found.chart.offset)
            answer = compiled.unrepeat(cand)
            assert answer is not None and compiled.singleton(cand)
            for probe in range(20):
                z = found.chart.offset
                for g in found.chart.directions:
                    if rng.getrandbits(1):
                        z ^= g
                repaired = found.apply(z)
                assert compiled.singleton(repaired) and compiled.unrepeat(repaired) is not None
                counts["whole-certificate output checks"] += 1
            if count==1 or (count==2 and h==1):
                target = CubicOccurrenceCompletion(rows)
                chosen = {i for i in range(len(rows)) if answer>>i & 1}
                colors = target.lift(chosen,rng)
                assert target.decode(colors)==chosen
                factor,half = half_set_from_color(target.graph,colors)
                native,nrows,loss = packed_native_word(len(target.graph),half,factor)
                assert target.pins <= factor and native.sites>0 and loss==0
                counts["complete original words"] += 1
                counts["perfect numbered rows"] += nrows
    return counts


if __name__ == "__main__":
    for test in (exhaustive_certificates,sharp_and_high_degree,projected_cubic_outputs):
        print(test.__name__,dict(test()),flush=True)
