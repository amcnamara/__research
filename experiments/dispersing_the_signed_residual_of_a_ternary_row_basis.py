"""Choose a dual row basis spread over exterior components and interpolate only its signed residual."""

from collections import defaultdict
from dataclasses import dataclass

import networkx as nx

from grouped_tree_selection import insert as add_independent
from realizing_odd_words_on_covers_of_whole_components import decoded_odd_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from tutte_matching_blocks import independent_transversal, kernel
from whole_component_pivot_laws import model_from_rows, phase


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def relation_columns(rows):
    names = sorted({abs(v) for row in rows for v in row})
    index = {v:i for i,v in enumerate(names)}
    masks = [sum(1 << index[abs(v)] for v in row) for row in rows]
    relations = kernel(masks)
    columns = [0]*len(rows)
    blocks = nx.utils.UnionFind()
    target = sum(phase(row) << e for e,row in enumerate(rows))
    syndrome = 0
    for j,relation in enumerate(relations):
        support = list(indices(relation))
        blocks.union(*support)
        for e in support:
            columns[e] |= 1 << j
        syndrome |= ((target & relation).bit_count()%2) << j
    return columns,syndrome,sorted(tuple(sorted(group)) for group in blocks.to_sets())


def pair_correction(group,columns,target,colors,occupied):
    by_value = defaultdict(dict)
    for e in group:
        by_value[columns[e]].setdefault(colors[e],e)
    best,score = (),-1
    for e in group:
        for f in by_value.get(columns[e]^target,{}).values():
            new = len({colors[e],colors[f]}-occupied)
            if new > score:
                best,score = (e,f),new
            if score == 2:
                return best
    return best


def signed_columns(columns,syndrome,blocks,colors,*,pairs):
    """Fix an optional two-row correction while keeping all one-row corrections available."""
    out = [0]*len(columns)
    types,fixed,occupied = [],[],set()
    for group in blocks:
        domain = 0
        for e in group:
            domain |= columns[e]
        target = syndrome & domain
        hits = [e for e in group if columns[e] == target]
        if not target:
            types.append(("consistent",domain.bit_count(),0))
        elif hits:
            marker = domain & -domain
            for e in hits:
                out[e] = marker
            types.append(("one row",domain.bit_count(),len(hits)))
        elif pairs and (pair := pair_correction(group,columns,target,colors,occupied)):
            fixed.extend(pair)
            occupied.update(colors[e] for e in pair)
            types.append(("two rows",domain.bit_count(),2))
        else:
            for e in group:
                out[e] = columns[e]
            types.append(("full block",domain.bit_count(),len(group)))
    return out,types,tuple(fixed)


def dispersed_indices(columns,colors,preset=()):
    # Two copies of the same vector in one component are interchangeable in this intersection.
    by_color = defaultdict(dict)
    occupied = {colors[e] for e in preset}
    for e,(column,color) in enumerate(zip(columns,colors,strict=True)):
        if column and color not in occupied:
            by_color[color].setdefault(column,e)
    groups = [list(by_color[c].items()) for c in sorted(by_color)]
    partial = independent_transversal([],groups,partial=True)
    representatives = tuple(sorted(partial.values()))
    basis = {}
    chosen = [e for e in representatives if add_independent(basis,columns[e])]
    if len(chosen) != len(representatives):
        raise ArithmeticError("the selected component representatives are dependent")
    for e,column in enumerate(columns):
        if add_independent(basis,column):
            chosen.append(e)
    combined = (*preset,*chosen)
    distinct = len(occupied)+len(representatives)
    if len({colors[e] for e in combined}) != distinct:
        raise ArithmeticError("basis extension used a color missed by a maximum transversal")
    return combined,distinct


@dataclass
class BasisWord:
    word: dict
    cost: int
    before_flips: int
    nullity: int
    support: tuple
    distinct: int
    even_rows: tuple
    blocks: list


def dispersed_basis_word(rows,half=15,*,use_signs=True):
    model = model_from_rows(rows,half)
    owner = {v:c for c,sites in model.sites.items() for v in sites}
    colors = [owner[abs(a)] for _,a,_ in model.rows]
    columns,syndrome,groups = relation_columns(model.rows)
    nullity = max(map(int.bit_length,columns),default=0)
    if use_signs:
        schemes = [signed_columns(columns,syndrome,groups,colors,pairs=False)]
        paired = signed_columns(columns,syndrome,groups,colors,pairs=True)
        if paired[2]:
            schemes.append(paired)
    else:
        schemes = [(columns,[],())]
    answers = []
    for auxiliary,blocks,preset in schemes:
        support,distinct = dispersed_indices(auxiliary,colors,preset)
        omitted = set(support)
        order = [e for e in range(len(model.rows)) if e not in omitted] + list(support)
        reordered = [model.rows[e] for e in order]
        word,cost,before,skipped = decoded_odd_word(reordered,half)
        failed = tuple(order[j] for j in skipped)
        if not set(failed) <= omitted or cost > min(len(support)-distinct,len(support)//2):
            raise ArithmeticError("the word exceeded its dispersed parity support allowance")
        answers.append(BasisWord(word,cost,before,nullity,support,distinct,failed,blocks))
    return min(answers,key=lambda r:(r.cost,min(len(r.support)-r.distinct,len(r.support)//2),len(r.support)))


def native_basis_word(printed,half=15,*,use_signs=True):
    rows,kind,mapping = recover_printed_junctions(printed)
    result = dispersed_basis_word(rows,half,use_signs=use_signs)
    return _physical_word(printed,rows,kind,mapping,result.word,result.cost), result
