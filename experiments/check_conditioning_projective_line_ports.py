"""Check rare complete port slices, two-point minima and the bare/decorated physical input reader."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_gluing_independent_projective_points import tetrahedron
from check_recovering_signed_five_row_paths import scramble
from check_sampling_signed_projective_line_quartets import Choices
from check_sat_loss_at_five_row_junctions import print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from conditioning_the_three_points_of_a_projective_line import ProjectiveLineSlice
from gluing_independent_points_of_projective_quartets import IndependentPointAssembly
from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import COLD,ProjectiveQuartetLaw


def small_slices():
    rng = Random(2427)
    atoms = draws = 0
    for s in (3,4):
        g = ProjectiveLines(s)
        signs = g.syndrome(rng.getrandbits(g.points)) ^ ((1 << (g.order//4-1))-1)
        rows = g.raw_rows(signs)
        hist = [Counter() for _ in range(8)]
        for x in range(1<<g.points):
            hist[x&7][(g.syndrome(x)^signs).bit_count()] += 1
        for dec in (False,True):
            for t in (Q(1,3),COLD):
                law = ProjectiveQuartetLaw(rows,dec,t)
                for pattern,counts in enumerate(hist):
                    pins = {v:pattern>>(v-1)&1 for v in (1,2,3)}
                    sector = ProjectiveLineSlice(law,pins)
                    exact = sum(n*law.good**(len(g.lines)-e)*law.bad**e for e,n in counts.items())
                    assert sector.relative_partition(Q(1,100)) == (1 << (len(rows)+1))*exact
                    assert sector.minimum == min(counts)
                    word = sector.sample_junction(rng)
                    assert word&7 == pattern and law.source_loss(word) >= sector.minimum
                    full = sector.minimum_word()
                    assert direct_loss(rows,full) == sector.minimum and all(full[v]==b for v,b in pins.items())
                    atoms += 1
                    if pattern in (0,1) and s==3:
                        sampled = sector.sample_exact(rng)
                        conditional_atom(rows,{v:sampled[v] for v in law.names[1:]},sampled,dec,t)
                        draws += 1
    return atoms,draws


def large_conditional_counts(g, signs):
    free = [j for j in range(1,g.order) if j & (j-1)]
    halves = []
    for group in (free[::2],free[1::2]):
        a = [0]
        for site in group:
            a += [x^g.stars[site] for x in a]
        halves.append(a)
    # Split the additions by the marked record bit before the disjoint quadratic loops.
    marked = 1 << g.line_index(1,2)
    bins = [[0]*(len(g.lines)+1) for _ in range(2)]
    for i in range(2):
        left = [x^signs for x in halves[0] if bool(x&marked)==i]
        for j in range(2):
            right = [x for x in halves[1] if bool(x&marked)==j]
            target = bins[i^j]
            for l in left:
                for r in right:
                    target[(l^r).bit_count()] += 1
    return bins


def two_point_competitor():
    rng = Random(827)
    g = ProjectiveLines(5)
    marked = {1,2,3}
    errors = [i for i,line in enumerate(g.lines) if 4 in line and not marked.intersection(line)][:7]
    signs = sum(1 << i for i in errors)
    rows = g.raw_rows(signs)
    bins = large_conditional_counts(g,signs)
    assert sum(map(sum,bins)) == 1<<26
    assert next(i for i,v in enumerate(bins[0]) if v) == 7
    assert next(i for i,v in enumerate(bins[1]) if v) == 21 and bins[1][21] == 3
    tail_trials = draws = 0
    for dec in (False,True):
        t = Q(1,10000)
        law = ProjectiveQuartetLaw(rows,dec,t)
        for parity in (0,1):
            sector = ProjectiveLineSlice(law,{1:parity,2:0,3:0})
            exact = g.order//4 * sum(n*law.ratio**(e-sector.minimum) for e,n in enumerate(bins[parity]) if n)
            tolerance = Q(1,1000)
            lower = (g.order//4)*sector.low_weight
            assert lower < exact <= (1+tolerance)*lower
            estimate = sector.relative_partition(tolerance)
            assert estimate == (1 << (len(rows)+1))*law.good**(len(g.lines)-sector.minimum)*law.bad**sector.minimum*lower
            for sites in combinations(range(1,12),3):
                e = sum(1 << (v-1) for v in sites)
                script = [sum(sector.weights)-1] + [1-(e>>j&1) for j in range(g.points)]
                result = sector._try_orbit(Choices(script))
                if (e&7).bit_count()%2 != parity:
                    assert result is None
                    continue
                assert result == e
                delta = law.source_loss(e)-sector.minimum
                accept = sector.step**3*law.ratio**(delta-3*sector.h)
                assert 0 < accept <= 1 and accept*Q(1,sector.den**3) == law.ratio**delta
                tail_trials += 1
        cold = ProjectiveQuartetLaw(rows,dec)
        rare = ProjectiveLineSlice(cold,{1:1,2:0,3:0})
        assert rare.minimum == 21 and set(w.bit_count() for w in rare.low[21]) == {2}
        assert min(cold.source_loss(1 << (v-1)) for v in marked) == 22
        assert (1 << 26)*cold.ratio**14 < Q(1,1 << 3390)
        _,_,blocks = print_native(rows,dec)
        for _ in range(2):
            full = rare.sample_exact(rng)
            assert all(full[v] == b for v,b in rare.pins.items())
            assert direct_loss(rows,full) == 21 and sum(direct_loss(b,full) for b in blocks) >= 21
            draws += 1
    return sum(map(sum,bins)),bins[1][21:23],tail_trials,draws


def received_native():
    rng = Random(77)
    (rows,_),_ = tetrahedron()
    recorded = draws = 0
    for dec in (False,True):
        physical,rename = scramble(rows,dec,rng)
        old_pins = {1:1,5:0}
        new_pins = {abs(rename(v)):bit^(rename(v)<0) for v,bit in old_pins.items()}
        bare = IndependentPointAssembly(rows,dec,Q(1,3),pins=old_pins)
        observed = IndependentPointAssembly.from_printed(physical,Q(1,3),pins=new_pins)
        assert bare.relative_partition(Q(1,50)) == observed.relative_partition(Q(1,50))
        actual = observed.minimum_word()
        assert direct_loss(physical,actual) == 4
        for _ in range(3):
            full = observed.sample_exact(rng)
            assert set(full) == {abs(v) for r in physical for v in r}
            assert all(full[v] == b for v,b in new_pins.items())
            old = {v:full[abs(rename(v))]^(rename(v)<0) for v in {abs(lit) for r in rows for lit in r}}
            assert direct_loss(physical,full) >= direct_loss(rows,old) >= 4
            draws += 1
        recorded += 4*len(physical)
    return recorded,draws


def flat_and_received_single_blocks():
    g = ProjectiveLines(3)
    rng = Random(181)
    scores = draws = 0
    for dec in (False,True):
        flat_rows = g.raw_rows(39)
        flat = ProjectiveQuartetLaw(flat_rows,dec,1,free_names=(9999,))
        pins = {1:0,2:1,3:1}
        sector = ProjectiveLineSlice(flat,pins)
        full = sector.sample_exact(rng)
        assert sector.minimum is None and 9999 in full
        assert all(full[v]==b for v,b in pins.items())
        assert sector.relative_partition(Q(1,100)) == 1 << (len(full)-3)
        rows = g.raw_rows(1)
        physical,rename = scramble(rows,dec,rng)
        target = {abs(rename(v)):b ^ (rename(v)<0) for v,b in pins.items()}
        original = ProjectiveLineSlice(ProjectiveQuartetLaw(rows,dec,Q(1,3)),pins)
        received = ProjectiveLineSlice.from_printed(physical,target,Q(1,3))
        assert received.relative_partition(Q(1,100)) == original.relative_partition(Q(1,100))
        for full,expected in ((received.minimum_word(),received.minimum),(received.sample_exact(rng),None)):
            assert set(full) == {abs(v) for row in physical for v in row}
            assert all(full[v]==b for v,b in target.items())
            loss = direct_loss(physical,full)
            assert loss >= received.minimum and (expected is None or loss == expected)
            scores += len(physical)
        draws += 2
    return scores,draws


if __name__ == "__main__":
    print("exact fixed-pattern full partitions and small native conditional atoms",small_slices(),flush=True)
    print("independent orbit census, rare bins, accepted scripted tail atoms, full rare draws",two_point_competitor(),flush=True)
    print("arbitrary received physical frames, literal row scores and full draws",received_native(),flush=True)
    print("flat free names, received single blocks and directly scored rows",flat_and_received_single_blocks(),flush=True)
