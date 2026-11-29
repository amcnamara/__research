"""Check dictionary optimality, the native strict crossing and the exact three-clause fiber cost."""

from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from grouped_tree_selection import rank
from reading_three_sat_inside_a_fixed_compact_parity_fiber import (
    BalancedRows,clause_fiber,connected_bounded_triples,marked_rows,selected_center,unrestricted_word,
)
from realizing_odd_words_on_covers_of_whole_components import decoded_odd_word
from recovering_signed_five_row_paths import recover_printed_junctions
from repairing_even_literal_corners_in_a_fixed_ternary_parity_fiber import (
    coordinate_dictionary,corner_values,fiber_geometry,native_fiber_word,repair_fiber,select_fiber_word,
)
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from whole_component_pivot_laws import model_from_rows


def dictionary_controls(rng):
    checked = 0
    for width in (2,3,4):
        points = range(1,1 << width)
        planes = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(points,2)})
        for _ in range(40):
            spaces = [rng.choice(planes) for _ in range(10)]
            spaces.extend([(rng.choice(points),) for _ in range(3)])
            weights = Counter(v for U in spaces for v in U)
            axes,delta = coordinate_dictionary(spaces)
            best = max(sum(weights[v] for v in b) for b in combinations(points,width) if rank(b) == width)
            assert sum(weights[v] for v in axes) == best and delta == 23-best
            checked += 1
    for n in range(1,4):
        masks = range(1 << n)
        for pair in product(product(masks,range(2)),repeat=2):
            values = corner_values(pair)
            direct = [t for t in masks if all((t&v).bit_count()%2 == bit for v,bit in pair)]
            assert (values is None) == (not direct)
            if values is not None:
                assert direct == [t for t in masks if all((t&v).bit_count()%2 == bit for v,bit in values.items())]
    return checked


def bank_control(P):
    rows = []
    for p in range(1,P+1):
        # The complete first star and a clean negative component form a row basis.
        for j in list(range(15,30))+list(range(15)):
            a,b = P+2*j+1,P+2*j+2
            if j >= 15:
                rows.append((-p,a,b))
            elif p == 1:
                rows.append((p,-a,b))
            elif p%2:
                rows.append((p,-a,-b))
            else:
                rows.append((p,a,b))
    return rows


def native(rows,rng):
    outputs = []
    for decorated in (False,True):
        printed = [r for block in print_native(rows,decorated)[2] for r in block]
        hidden,_ = transformed(printed,rng)
        word,result = native_fiber_word(hidden)
        assert literal_score(hidden,word) == result.cost == 0
        outputs.append((len(hidden),result.missing_axes,result.cost))
    return outputs


def bank_trials(rng):
    trials = []
    for P in (9,17,41,65):
        rows = bank_control(P)
        center,old,_,even = decoded_odd_word(rows)
        res = repair_fiber(rows,center)
        assert old == 15*((P-1)//2) and 32*old > 3*len(rows)
        assert len(even) == 15*(P-1) and res.missing_axes == res.cost == 0 and res.perfect_possible
        assert literal_score(rows,res.word) == 0
        shuffled = rows.copy()
        rng.shuffle(shuffled)
        assert select_fiber_word(shuffled).cost == 0
        trials.append((len(rows),len(even),old,len(res.axes),res.cost))
    return trials,native(bank_control(17),rng)


def fano_source():
    b = BalancedRows(5)
    pivots,marked = {},[]
    for i,j in combinations(range(1,5),2):
        p = b.fresh()
        pivots[i,j] = p
        marked.append(b.enforce_even((p,i,j)))
    c,d = b.fresh(),b.fresh()
    b.rows.extend(((pivots[1,2],c,-d),(pivots[3,4],c,-d)))
    rows = b.finish()
    ordered = [r for j,r in enumerate(rows) if j not in marked]+[rows[j] for j in marked]
    center,_,_,_ = decoded_odd_word(ordered)
    normals,corners = fiber_geometry(rows,center)
    assert rank([normals[i] for i in range(1,5)]) == 3
    spaces = [values for _,values in corners]
    assert len(spaces) == len({tuple(sorted(v)) for v in spaces}) == 6
    res = repair_fiber(rows,center)
    assert len(res.axes) == res.missing_axes == len(res.discarded_rows) == 3
    assert sum(1 for v in set().union(*[set(S) for S in spaces]) if sum(v in S for S in spaces) == 3) == 4
    return len(rows),len(corners),len(res.axes),res.missing_axes,len(res.discarded_rows),res.cost


def all_directions_agree(rows,first,second):
    return all(not sum(first[abs(v)] ^ second[abs(v)] for v in row)%2 for row in rows)


def verifier_gate(rng):
    clauses = [tuple(sign*(j+1) for j,sign in enumerate(signs)) for signs in product((-1,1),repeat=3)]
    bounded = connected_bounded_triples([*clauses,(4,5,6)])
    assert max(Counter(abs(v) for row in bounded for v in row).values()) == 5
    assert nx.is_connected(model_from_rows(clause_fiber(bounded).rows).interaction)
    results = []
    for source in ([(-1,2,-3)],clauses[:-1],clauses):
        data = clause_fiber(source)
        assert marked_rows(data.rows) == data.active
        center = selected_center(data.rows)
        best = len(source)
        for bits in product(range(2),repeat=3):
            z = dict(enumerate(bits,1))
            w = data.extend(z)
            price = literal_score(data.rows,w)
            assert all_directions_agree(data.rows,center,w) and price == literal_score(source,z)
            best = min(best,price)
        global_word,global_cost = unrestricted_word(data.rows)
        assert literal_score(data.rows,global_word) == global_cost == 0
        signed = [(p,rng.choice((-a,a)),rng.choice((-b,b))) for p,a,b in data.rows]
        assert unrestricted_word(signed)[1] == 0
        repair = repair_fiber(data.rows,center)
        assert repair.cost >= best
        if not repair.missing_axes:
            assert repair.perfect_possible == (best == 0)
        results.append((len(source),len(data.rows),len(data.active),best,global_cost,repair.missing_axes,repair.cost))
    return results


def native_gate(rng,clauses,minimum):
    source = clause_fiber(clauses)
    result = []
    for decorated in (False,True):
        original = [r for block in print_native(source.rows,decorated)[2] for r in block]
        hidden,_ = transformed(original,rng)
        rows,kind,mapping = recover_printed_junctions(hidden)
        active = marked_rows(rows)
        assert len(active) == 2*len(clauses)
        center = selected_center(rows)
        evens = tuple(i for i,row in enumerate(rows) if sum(center[abs(v)] == (v>0) for v in row)%2 == 0)
        assert active == evens
        w,cost = unrestricted_word(rows)
        physical = _physical_word(hidden,rows,kind,mapping,w,cost)
        assert literal_score(hidden,physical) == cost == 0
        repaired = repair_fiber(rows,center)
        fixed = _physical_word(hidden,rows,kind,mapping,repaired.word,repaired.cost)
        assert literal_score(hidden,fixed) == repaired.cost >= minimum
        result.append((len(hidden),len(active),repaired.missing_axes,repaired.cost,cost))
    return result


if __name__ == "__main__":
    rng = Random(1003901)
    print("Maximum-weight dictionaries and exact affine corners",dictionary_controls(rng),flush=True)
    print("Native strict crossings and hidden words",bank_trials(rng),flush=True)
    print("Six genuine planes of one binary rank-three space",fano_source(),flush=True)
    print("Actual three-clause losses with named terminals fixed",verifier_gate(rng),flush=True)
    negative = [tuple(sign*(j+1) for j,sign in enumerate(signs)) for signs in product((-1,1),repeat=3)]
    print("Hidden retrieval of the charged fiber and literal words",native_gate(rng,[(-1,2,-3),(1,-2,4)],0),
          native_gate(rng,negative,1),flush=True)
