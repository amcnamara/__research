"""Literal ordinary minima, tolerant syndromes and high-girth sign-repair controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_odd_bases_on_signed_source_clauses import points
from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from girth_in_the_truth_heat_bath_barrier import incidence_girth
from odd_bases_on_signed_source_clauses import basis_fiber, greedy_basis, join_cells, odd_equation
from sign_queries_for_odd_source_cells import ROTATIONS, oriented_cell
from signed_completions_inside_ordinary_row_bases import (
    conditional_library_choices, draw_repaired_signing, high_girth_rank_scopes,
    latin_five_fixture, plant_zero_basis, signed_corners, trap_latin_basis,
)


def latin_certificate():
    rows = latin_five_fixture()
    basis = greedy_basis(rows, range(25))
    equations = [odd_equation(rows[j]) for j in basis]
    masks = literal_masks(rows)
    minimum = [len(rows)+1]*(len(basis)+1)
    count = Counter()
    for x in range(1 << 15):
        errors = sum((x&a).bit_count()%2 != b for a,b in equations)
        cost = loss(masks, x)
        minimum[errors] = min(minimum[errors], cost)
        count[errors, cost] += 1
    assert count[0, 3] == 4 and minimum[0] == 3 and cost == loss(masks, 0) == 0
    assert sorted(points(basis_fiber(rows, basis))) == [11277, 12274, 20498, 21485]
    good_basis = greedy_basis(rows, [j for j, row in enumerate(rows) if odd_equation(row)[1]==0])
    assert len(good_basis) == len(basis) == 13
    all_equations = [odd_equation(row) for row in rows]
    shifts = (0, 31 | (31<<5), 31 | (31<<10), (31<<5) | (31<<10))
    excluded = []
    for x in range(1 << 15):
        orbit = [x ^ shift for shift in shifts]
        if x != min(orbit) or min(loss(masks, u) for u in orbit) < 3:
            continue
        compatible = tuple(i for i,(a,b) in enumerate(all_equations) if (a&x).bit_count()%2 == b)
        if len(compatible) >= 13 and len(greedy_basis(rows,compatible)) == 13:
            assert len(compatible) == 13
            excluded.append(compatible)
    assert len(excluded) == 3 and basis in excluded
    printed = 0
    for x in (0, (1<<15)-1, *points(basis_fiber(rows,basis))):
        for decorated in (False, True):
            printed += realize_source_word(rows,x,decorated)
    for copies in (2, 3, 8):
        joined = join_cells([rows]*copies)
        indices = (tuple(i+25*b for b in range(copies) for i in excluded[b%3])
                   +tuple(range(25*copies,len(joined))))
        assert len(indices) == len(greedy_basis(joined, range(len(joined))))
        assert 3*copies*32 > 3*len(joined)
        if copies <= 3:
            scores = [loss(literal_masks(joined), x) for x in points(basis_fiber(joined, indices))]
            assert len(scores) == 4**copies and set(scores) == {3*copies}
    return tuple(minimum[:4]), len(excluded), printed


def first_moment_and_repairs():
    scopes = tuple((1+a, 3+b, 5+(a^b)) for a,b in product(range(2),repeat=2))
    bases = [greedy_basis(scopes, order) for order in ((0,1,2,3),(3,2,1,0))]
    rank = len(bases[0])
    totals = [Counter() for _ in bases]
    minimal = 0
    for cs in product(range(1,7), repeat=4):
        rows = signed_corners(scopes, cs)
        right = [odd_equation(row)[1] for row in rows]
        repaired, zero_basis, edited = plant_zero_basis(scopes, cs)
        assert len(zero_basis) == rank and all(repaired[j].bit_count()==1 for j in zero_basis)
        assert sum(u!=v for u,v in zip(cs,repaired)) == len(edited)
        zero = [j for j,b in enumerate(right) if b==0]
        for k in range(len(edited)):
            assert all(len(greedy_basis(scopes,zero+list(extra)))<rank
                       for extra in combinations([j for j,b in enumerate(right) if b],k))
        minimal += 1
        masks = literal_masks(rows)
        syndromes = [odd_equation(row) for row in rows]
        for u in range(64):
            failures = [loss([row],u) for row in masks]
            errors = [(a&u).bit_count()%2!=b for a,b in syndromes]
            for index,basis in enumerate(bases):
                nonbasis = next(i for i in range(4) if i not in basis)
                totals[index][sum(errors[j] for j in basis), failures[nonbasis]] += 1
    for table in totals:
        for error, failed in product(range(rank+1),range(2)):
            expected = F(6**4*64*comb(rank,error),2**rank)*F(1 if failed else 7,8)
            assert table[error,failed] == expected
    return minimal, len(totals)*(rank+1)*2, 6**4*64*len(bases)


def arbitrary_latin_bases():
    rng = Random(80526)
    scopes = tuple(tuple(map(abs,row)) for row in latin_five_fixture())
    checked = set()
    for _ in range(160):
        order = rng.sample(range(25),25)
        basis = greedy_basis(scopes, order)
        rows = trap_latin_basis(basis)
        costs = [loss(literal_masks(rows),u) for u in points(basis_fiber(rows,basis))]
        assert costs == [3]*4
        assert loss(literal_masks(rows),0) == loss(literal_masks(rows),(1<<15)-1) == 0
        checked.add(tuple(sorted(basis)))
    return len(checked)


def scaffold_controls():
    fixtures = draws = checked_rows = 0
    rng = Random(788)
    for n, cap, g, stages in ((3,3,4,2),(5,6,4,3),(7,6,6,2),(9,12,4,3)):
        rows, packs = high_girth_rank_scopes(n,cap,g,stages)
        assert incidence_girth(3*n,rows)>g and len(set(rows))==len(rows)
        tally = Counter(v for row in rows for v in row)
        assert len(tally)==3*n and max(tally.values())<=cap
        assert all(all(i*n < v <= (i+1)*n for i,v in enumerate(row)) for row in rows)
        end = (3*n-1)//2
        used = set(rows[0])
        for row in rows[1:end]:
            assert len(used.intersection(row))==1
            used.update(row)
        assert len(used)==3*n
        for pack in packs:
            assert pack == tuple(range(end, end+len(pack)))
            assert len(greedy_basis(rows,pack))==len(pack)
            end += len(pack)
        for _ in range(8):
            signed, chosen, edits = draw_repaired_signing(rows,len(rows),rng)
            assert len(chosen)==len(greedy_basis(rows,range(len(rows))))
            assert all(odd_equation(signed[j])[1]==0 for j in chosen)
            assert loss(literal_masks(signed),0)==loss(literal_masks(signed),(1<<(3*n))-1)==0
            assert all(j in chosen for j in edits)
            draws += 1
        fixtures += 1
        checked_rows += len(rows)
    return fixtures, checked_rows, draws


def rotations_and_library():
    scopes = tuple((1+a,3+b,5+(a^b)) for a,b in product(range(2),repeat=2))
    histograms = 0
    for right in range(16):
        rotations = [oriented_cell(scopes,right,h) for h in ROTATIONS]
        for omitted in range(4):
            basis = tuple(j for j in range(4) if j != omitted)
            losses = []
            for rows in rotations:
                spectra = [loss(literal_masks(rows),u) for u in points(basis_fiber(rows,basis))]
                losses.append(sorted(spectra))
            assert all(l == losses[0] for l in losses)
            histograms += len(losses)
    rng = Random(229)
    menus = 0
    for k in range(1,10):
        bad = [[rng.randrange(2) for _ in range(5)] for _ in range(3)]
        library = [[rng.randrange(3) for _ in range(k)] for _ in range(12)]
        options = conditional_library_choices(bad, library)
        actual = sum(2**sum(bad[b][j] for b,j in zip(seq,options)) for seq in library)
        initial = sum(prod(1+F(sum(bad[b]),5) for b in seq) for seq in library)
        assert actual <= initial
        menus += 1
    return histograms, menus


def constants():
    cap = 2**32
    # n>=2^36, m>=3Dn/4. Each expression is normalized by n or m as appropriate.
    nullity = F(300,cap)
    expected_deficit = F(3,2**32)+nullity
    repair = F(1,2**21)-F(1,2**36)
    assert expected_deficit/repair < F(1,6)
    assert F(3,128) - (F(3,8)+F(1,2**20))*F(4,3*cap) > F(1,48)
    assert F(1,8192)-F(17,2**20)-nullity > F(1,10000)
    assert F(31,32)*13*25 > 12*26
    assert F(1,11000)-F(1,40000) > F(1,20000)
    return 5


if __name__ == "__main__":
    print("Latin minima by basis errors, all excluded full bases, printed rows", latin_certificate(), flush=True)
    print("distinct unsigned Latin bases trapped at optimum three", arbitrary_latin_bases(), flush=True)
    print("minimal rank repairs, first-moment bins and literal word/basis cases",
          first_moment_and_repairs(), flush=True)
    print("connected scaffold controls, printed scopes and repaired draws", scaffold_controls(), flush=True)
    print("rotation spectra and conditional-expectation menus", rotations_and_library(), flush=True)
    print("rational margin checks", constants(), flush=True)
