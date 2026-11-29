"""Construct whole-component covers, connect their prescribed odd words and decode renamed charges."""

from collections import Counter

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import attach_charged_cycles
from interpolating_a_basis_of_the_original_pivot_parities import insert
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from signed_population_classes_on_robust_row_inputs import loss
from spreading_whole_compact_components import WholeComponentCover
from whole_component_pivot_laws import joint_odd_law, model_from_rows, phase


def set_slot(cover, p, c, images):
    images = list(images)
    if sorted(images) != list(range(cover.layers)):
        raise ValueError("a whole-component socket needs a permutation")
    old = cover.perms[p,c]
    cover.graph.remove_edges_from(((p,i),(c,j)) for i,j in enumerate(old))
    cover.perms[p,c] = images
    cover.graph.add_edges_from(((p,i),(c,j)) for i,j in enumerate(images))


def component_masks(model, complete):
    """A row needs two different nonzero color vectors. Full marginals use a site basis."""
    masks = {}
    if complete:
        for sites in model.sites.values():
            masks.update((v,1 << i) for i,v in enumerate(sites))
    else:
        graph = nx.Graph((abs(a),abs(b)) for _,a,b in model.rows)
        colors = nx.coloring.greedy_color(graph, strategy="largest_first")
        masks = {v:1+color for v,color in colors.items()}
    return masks, 1 << max(masks.values()).bit_length()


def merge_prescribed(cover, pivot_bits):
    """Swap two equal-valued copies of a cyclic socket whenever they are in different pieces."""
    bridges = {frozenset(edge) for edge in nx.bridges(cover.model.interaction)}
    cyclic = [(p,c) for p,c,_ in cover.slots if frozenset((p,c)) not in bridges]
    merges = 0
    while True:
        parts = list(nx.connected_components(cover.graph))
        if len(parts) == 1:
            return parts, merges
        labels = {v:i for i,part in enumerate(parts) for v in part}
        mate = None
        for p,c in cyclic:
            seen = {}
            for i in range(cover.layers):
                bit = pivot_bits[p,i]
                prior = seen.setdefault(bit,i)
                if labels[p,i] != labels[p,prior]:
                    mate = p,c,i,prior
                    break
            if mate is not None:
                break
        if mate is None:
            return parts, merges
        cover._swap(*mate)
        merges += 1


def restrict_to_piece(cover,word,part):
    sheets = {v:sorted(i for u,i in part if u == v) for v in cover.model.interaction}
    k = len(next(iter(sheets.values())))
    if k == 0 or any(len(s) != k for s in sheets.values()):
        raise ArithmeticError("a connected piece did not cover the connected base")
    out = WholeComponentCover(cover.model,k)
    where = {v:{a:j for j,a in enumerate(s)} for v,s in sheets.items()}
    for p,c,_ in cover.slots:
        set_slot(out,p,c,(where[c][cover.perms[p,c][j]] for j in sheets[p]))
    new_word = {}
    for v,s in sheets.items():
        names = (v,) if v > 0 else cover.model.sites[v]
        for x in names:
            for j,old in enumerate(s):
                new_word[out.lifted_name(x,j)] = word[cover.lifted_name(x,old)]
    return out,new_word


def honest_cover(model, *, complete=False):
    """The selected connected piece is always honest; an odd-inconsistent base retains all sheets."""
    if not nx.is_connected(model.interaction):
        raise ValueError("connected ordinary input required")
    masks,K = component_masks(model,complete)
    cover = WholeComponentCover(model,K)
    word = {cover.lifted_name(v,j):(mask & j).bit_count()%2 for v,mask in masks.items() for j in range(K)}
    pivot_bits = {(p,j):j%2 for p in model.pivots for j in range(K)}
    word.update((cover.lifted_name(p,j),bit) for (p,j),bit in pivot_bits.items())
    for p,c,row in cover.slots:
        _,a,b = row
        difference = masks[abs(a)] ^ masks[abs(b)]
        groups = [[],[]]
        for j in range(K):
            groups[phase(row) ^ ((difference & j).bit_count()%2)].append(j)
        if len(groups[0]) != K//2 or len(groups[1]) != K//2:
            raise ArithmeticError("a pivot socket did not receive both bits equally")
        set_slot(cover,p,c,[j for pair in zip(*groups,strict=True) for j in pair])
    parts,merges = merge_prescribed(cover,pivot_bits)
    if len(parts) > 1:
        if joint_odd_law(model)[0] is None:
            raise ArithmeticError("unmergeable components on an odd-inconsistent base")
        cover,word = restrict_to_piece(cover,word,min(parts,key=lambda s:min(s)))
    rows = cover.print_rows()
    if any(sum(word[abs(v)] == (v > 0) for v in row)%2 != 1 for row in rows):
        raise ArithmeticError("the lifted word violates a prescribed odd row")
    return cover,word,K,merges


def twisted_cover(model,degree):
    if not nx.is_connected(model.interaction):
        raise ValueError("connected ordinary input required")
    cover = WholeComponentCover(model,degree)
    if degree > 1:
        if nx.is_tree(model.interaction):
            raise ValueError("a tree has only one-sheet connected covers")
        x,y = nx.find_cycle(model.interaction)[0]
        p,c = (x,y) if x > 0 else (y,x)
        set_slot(cover,p,c,[(i+1)%degree for i in range(degree)])
    if not nx.is_connected(cover.graph):
        raise ArithmeticError("the single cyclic socket did not connect the copies")
    return cover


def twist_backtrace(cover,word):
    """A single cyclic socket changes at most floor(k/2) total failures among k sheets."""
    names = {abs(v) for row in cover.model.rows for v in row}
    best,minimum = None,None
    for i in range(cover.layers):
        sheet = {v:word[cover.lifted_name(v,i)] for v in names}
        lost = loss(cover.model.rows,sheet)
        if minimum is None or lost < minimum:
            best,minimum = sheet,lost
    return best,minimum


def identical_charge(cover,graph):
    """Use the same base attachment in every sheet, with identity incidences on new pivots."""
    expanded,core = attach_charged_cycles(cover.model.rows,graph,cover.model.half)
    model = model_from_rows(expanded,cover.model.half)
    out = WholeComponentCover(model,cover.layers)
    for (p,c),images in cover.perms.items():
        set_slot(out,p,c,images)
    return out,tuple(tuple(out.lifted_name(v,j) for v in row) for row in core for j in range(out.layers))


def decoded_odd_word(rows,half=15):
    """Interpolate any row basis, then choose the lower literal loss of each component and its complement."""
    model = model_from_rows(rows,half)
    names = sorted({abs(v) for row in model.rows for v in row})
    where = {v:i for i,v in enumerate(names)}
    pivot = {}
    defects = []
    for i,row in enumerate(model.rows):
        mask = sum(1 << where[abs(v)] for v in row)
        if not insert(pivot,mask,phase(row)):
            defects.append(i)
    x = 0
    for j,(m,b) in sorted(pivot.items()):
        x |= (b ^ ((m & x).bit_count()%2)) << j
    word = {v:(x >> i)&1 for v,i in where.items()}
    original = loss(model.rows,word)
    optimize_component_orientations(model,word)
    return word,loss(model.rows,word),original,tuple(defects)


def optimize_component_orientations(model,word):
    """Choose the lower literal loss in each exterior component without changing any row parity."""
    for c,sites in model.sites.items():
        local = model.by_component[c]
        first = loss(local,word)
        for v in sites:
            word[v] ^= 1
        if loss(local,word) >= first:
            for v in sites:
                word[v] ^= 1


def native_decoded_word(printed,half=15):
    rows,kind,mapping = recover_printed_junctions(printed)
    raw,lost,before,defects = decoded_odd_word(rows,half)
    return _physical_word(printed,rows,kind,mapping,raw,lost),lost,before,defects


def multiplicity_account(cover,selected):
    """Independent sums on the lift and on nested level sets of selected base multiplicities."""
    if any(c >= 0 or (c,j) not in cover.graph for c,j in selected):
        raise ValueError("each selected object must be an actual lifted exterior component")
    depths = Counter(c for c,j in selected)
    lift = Counter(node for c in selected for node in cover.graph[c])
    shared = sum(n for n in lift.values() if n >= 2)
    levels = []
    for j in range(1,max(depths.values(),default=0)+1):
        level = [c for c,n in depths.items() if n >= j]
        active = Counter(p for c in level for p in cover.model.interaction[c])
        levels.append((len(level),sum(n for n in active.values() if n >= 2)))
    return shared,levels
