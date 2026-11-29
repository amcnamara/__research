"""Recover coordinate axes for forbidden literal corners on a full signed ternary parity fiber."""

from collections import Counter
from dataclasses import dataclass

from conditional_implication_moments import solve_gf2
from gaussian_witnesses_on_signed_ordinary_triples import loss
from grouped_tree_selection import insert as add_independent
from implication_pair_selection import solve_binary
from realizing_odd_words_on_covers_of_whole_components import decoded_odd_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from whole_component_pivot_laws import model_from_rows, phase


def corner_values(forms):
    """Possible values of every normal on the common zero-literal flat, or None if it is empty."""
    values = {0:0}
    for normal,target in forms:
        if normal in values:
            if values[normal] != target:
                return None
        else:
            values.update({old ^ normal:bit ^ target for old,bit in values.items()})
    return {normal:bit for normal,bit in values.items() if normal}


def coordinate_dictionary(spaces):
    weights = Counter(vector for space in spaces for vector in space)
    linear_basis = {}
    axes = tuple(v for v in sorted(weights,key=lambda v:(-weights[v],v))
                 if add_independent(linear_basis,v))
    missing = sum(len(space).bit_length() for space in spaces)-sum(weights[v] for v in axes)
    return axes,missing


def fiber_geometry(rows,center):
    names = sorted({abs(v) for row in rows for v in row})
    if any(center.get(v) not in (0,1) for v in names):
        raise ValueError("a Boolean center on every named site is required")
    index = {v:i for i,v in enumerate(names)}
    basis = {}
    for row in rows:
        add_independent(basis,sum(1 << index[abs(v)] for v in row))
    normals = {}
    width = 0
    for j,v in enumerate(names):
        if j+1 not in basis:
            normals[v] = 1 << width
            width += 1
            continue
        mask = basis[j+1] ^ (1 << j)
        normal = 0
        while mask:
            low = mask & -mask
            normal ^= normals[names[low.bit_length()-1]]
            mask ^= low
        normals[v] = normal
    corners = []
    for e,row in enumerate(rows):
        truths = [center[abs(v)] ^ int(v < 0) for v in row]
        if not sum(truths)%2:
            values = corner_values((normals[abs(v)],bit) for v,bit in zip(row,truths,strict=True))
            if values is not None:
                corners.append((e,values))
    return normals,corners


@dataclass
class FiberWord:
    word: dict
    cost: int
    axes: tuple
    missing_axes: int
    discarded_rows: tuple
    unavoidable_rows: tuple
    perfect_possible: bool | None


def repair_fiber(rows,center,half=15):
    rows = model_from_rows(rows,half).rows
    normals,corners = fiber_geometry(rows,center)
    axes,missing = coordinate_dictionary([values for _,values in corners])
    labels = {axis:i for i,axis in enumerate(axes,1)}
    clauses,discarded,unavoidable = [],[],[]
    for e,values in corners:
        if not values:
            unavoidable.append(e)
            continue
        literals = [labels[v] * (-1 if bit else 1) for v,bit in values.items() if v in labels]
        if len(literals) != len(values).bit_length():
            discarded.append(e)
        else:
            clauses.append((literals[0],literals[-1]))
    assignment = solve_binary(len(axes),clauses)
    word = {v:center[v] for v in normals}
    cost = loss(rows,word)
    if assignment is not None:
        t = solve_gf2((v,int(i in assignment)) for v,i in labels.items())
        if t is None:
            raise ArithmeticError("independent dictionary bits failed to lift")
        candidate = {v:bit ^ ((normals[v] & t).bit_count()%2) for v,bit in word.items()}
        price = loss(rows,candidate)
        if not len(unavoidable) <= price <= len(unavoidable)+len(discarded):
            raise ArithmeticError("the lifted literal loss exceeded the unresolved corners")
        if price < cost:
            word,cost = candidate,price
    possible = (True if cost == 0 else False if unavoidable or assignment is None or not discarded else None)
    return FiberWord(word,cost,axes,missing,tuple(discarded),tuple(unavoidable),possible)


def cross_profiles(model):
    """Test all star crosses when the received pivot-component incidence is complete bipartite."""
    if len(model.rows) != len(model.pivots)*len(model.sites):
        return
    by_component = {row:c for c,rows in model.by_component.items() for row in rows}
    for p in sorted(model.pivots):
        for c in sorted(model.sites):
            first,rest = [],[]
            for row in model.rows:
                (first if abs(row[0]) == p or by_component[row] == c else rest).append(row)
            yield first+rest


def signed_pair_center(model):
    if any(len(sites) != 2 for sites in model.sites.values()):
        return None
    target = {}
    for local in model.by_component.values():
        classes = [int(a < 0) ^ int(b < 0) for _,a,b in local]
        counts = Counter(classes)
        if len(counts) == 2 and counts[0] == counts[1]:
            return None
        for row,kind in zip(local,classes,strict=True):
            even = len(counts) == 2 and counts[kind] > counts[1-kind]
            target[row] = phase(row) ^ int(even)
    names = sorted({abs(v) for row in model.rows for v in row})
    index = {v:i for i,v in enumerate(names)}
    center = solve_gf2((sum(1 << index[abs(v)] for v in row),bit) for row,bit in target.items())
    if center is None:
        return None
    return {v:(center >> i)&1 for v,i in index.items()}


def select_fiber_word(rows,half=15):
    model = model_from_rows(rows,half)
    def test(order):
        center,_,_,_ = decoded_odd_word(order,half)
        return repair_fiber(model.rows,center,half)
    best = test(model.rows)
    if best.cost and (center := signed_pair_center(model)) is not None:
        trial = repair_fiber(model.rows,center,half)
        if trial.cost < best.cost:
            best = trial
    if best.cost:
        for order in cross_profiles(model):
            trial = test(order)
            if trial.cost < best.cost:
                best = trial
                if best.cost == 0:
                    break
    return best


def native_fiber_word(printed,half=15):
    rows,kind,mapping = recover_printed_junctions(printed)
    result = select_fiber_word(rows,half)
    return _physical_word(printed,rows,kind,mapping,result.word,result.cost),result
