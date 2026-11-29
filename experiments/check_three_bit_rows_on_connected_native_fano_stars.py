"""Exhaust local Fano obstructions and replay both native signed printers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_regular_cold_queries_and_long_plane_spin_pairs import span
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from overlapping_matching_error_patches import dependencies, indices
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from three_bit_rows_on_connected_native_fano_stars import (
    balanced_star_clauses, draw_fano_rows, fano_chart, joined_scopes,
)


def local_obstructions():
    parity = lambda r,x: (r & x).bit_count() % 2
    fano = {sum(parity(r,x) << (r-1) for r in range(1,8)) for x in range(8)}
    columns = fano-{0}
    frames = 0
    for a,b,c in permutations(columns,3):
        if a^b == c:
            continue
        assert (a & b & c).bit_count() == 1
        frames += 1
    assert frames == 168
    for i,j in combinations(range(7),2):
        assert sorted(Counter((x>>i&1,x>>j&1) for x in fano).values()) == [2]*4
    odd_tables = [v for v in range(16) if v.bit_count()%2]
    for u,v in product(odd_tables, repeat=2):
        assert len({(u>>j&1,v>>j&1) for j in range(4)}) <= 3
    comparisons = 0
    for u,v in product((F(1,10000), F(1,3), F(1,2), F(7,8)), repeat=2):
        atom = tuple((u if j&2 else 1-u)*(v if j&1 else 1-v) for j in range(4))
        for odd in odd_tables:
            for constant in (0,1):
                miss = sum(mass for j,mass in enumerate(atom) if (odd>>j&1) ^ constant)
                assert miss >= min(u,1-u)*min(v,1-v)
                comparisons += 1
    small = F(1,50000)
    assert 49*small < (F(1,30)-small)**2
    return frames, len(odd_tables)**2, comparisons


def independent_image(rows, site_count):
    columns = [sum((row >> j & 1) << i for i,row in enumerate(rows)) for j in range(site_count)]
    excluded = {check.bit_length()-1 for check in dependencies(columns)}
    basis = [col for j,col in enumerate(columns) if j not in excluded]
    return set(span(basis))


def physical(length, decorated, rng):
    scopes = joined_scopes(length)
    clauses = balanced_star_clauses(scopes)
    blocks = print_native(clauses,decorated)[2]
    printed, _ = transformed([row for block in blocks for row in block],rng)
    received, kind, _ = recover_printed_junctions(printed)
    assert kind == decorated
    source = SignedFourChecks(received)
    names = {v:j for j,v in enumerate(source.sites)}
    signs = odd_target(source.model.rows,source.pivots)
    rows = [sum(1 << names[abs(v)] for v in source.slots[p]) for p in source.pivots]
    full = [(row,signs>>i&1) for i,row in enumerate(rows)]
    occurrence = Counter(j for row in rows for j in indices(row))
    assert len(occurrence) == 104*length+1 and max(occurrence.values()) <= 128
    assert all(row.bit_count()==60 for row in rows)
    signed = Counter((abs(v),v<0) for group in source.slots.values() for v in group)
    assert all(signed[v,True]==signed[v,False] for v in names)
    by_row = Counter(full)
    assert set(by_row.values()) == {8}
    n = len(names)
    wanted = ((26*n+24)//25)//2*2
    remove = (len(rows)-wanted)//2
    # Remove both signs together and keep at least one pair of every mask.
    retained = []
    for row in sorted(set(rows)):
        take = min(remove,7)
        remove -= take
        retained.extend([(row,0),(row,1)]*(8-take))
    assert remove == 0 and len(retained) == wanted
    rng.shuffle(retained)
    basis, chart = fano_chart(retained)
    assert len(basis)==3*length and max(w.bit_count() for w,_ in chart)==3
    h = sum(label<<j for j,(_,label) in enumerate(retained))
    true = {word ^ h for word in independent_image([row for row,_ in retained],n)}
    output = {sum((((x & scope).bit_count()%2)^bit)<<j for j,(scope,bit) in enumerate(chart))
              for x in range(1 << len(basis))}
    assert len(output)==1 << (3*length) and output==true
    assert {y.bit_count() for y in output}=={wanted//2}
    for _ in range(16):
        word = sum(int(bit)<<j for j,bit in enumerate(draw_fano_rows(basis,chart,rng)))
        assert word in true
    # Removing a single occurrence destroys the required constant-energy check.
    try:
        fano_chart(retained[1:])
    except ValueError as exc:
        assert "multiplicities" in str(exc)
    else:
        raise AssertionError("accepted an unbalanced energy table")
    return len(printed),n,len(retained),len(true),max(occurrence.values())


if __name__=="__main__":
    rng = Random(71053)
    print("Independent Fano frames, shared-pair patterns and conditional bounds",local_obstructions(),flush=True)
    for decorated in (False,True):
        print("Shuffled print, sites, retained signs, exact records and maximum occurrence",
              physical(2,decorated,rng),flush=True)
