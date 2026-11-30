"""Backtrace a weighted quartet fit on the original exterior sites of a numbered SAT print."""

from collections import deque
from dataclasses import dataclass

from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from css_regular_recognition import linear_solve
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from optimizing_whole_star_failures_on_linear_interfaces import minimum_bad_blocks, ranks_and_suffix
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    bank_counts, lift_literal_word, quartet_loss,
)


def circuit_order(masks):
    """Group the fundamental circuits, then traverse each by degree and public scope."""
    canonical = sorted(masks)
    graph = [set() for _ in canonical]
    pivots = {}
    for i,scope in enumerate(canonical):
        row = masks[scope]
        tag = 1<<i
        while row and row.bit_length() in pivots:
            other,original = pivots[row.bit_length()]
            row ^= other
            tag ^= original
        if row:
            pivots[row.bit_length()] = row,tag
        else:
            neighbors = tag ^ (1<<i)
            while neighbors:
                bit = neighbors & -neighbors
                j = bit.bit_length()-1
                graph[i].add(j)
                graph[j].add(i)
                neighbors ^= bit
    seen = set()
    result = []
    for root in sorted(range(len(graph)),key=lambda i:(len(graph[i]),i)):
        if root in seen:
            continue
        component = []
        seen.add(root)
        queue = deque([root])
        while queue:
            v = queue.popleft()
            component.append(canonical[v])
            new = graph[v]-seen
            queue.extend(sorted(new,key=lambda i:(len(graph[i]),i)))
            seen.update(new)
        result.extend(reversed(component))
    return tuple(result)


@dataclass
class Quartets:
    widths: tuple
    states: int
    floor: int
    optimum: int | None
    word: dict | None
    method: str


def fit_signed_rows(counts, names, width_cap, *, supplied=None):
    """Use the supplied row order or one order constructed solely from the received masks."""
    if type(width_cap) is not int or width_cap < 0:
        raise ValueError("expected a nonnegative interface-rank cap")
    names = tuple(sorted(names))
    if len(set(names)) != len(names):
        raise ValueError("expected distinct exterior names")
    at = {v:i for i,v in enumerate(names)}
    masks = {}
    preferred = {}
    weights = {}
    floor = 0
    for scope,pair in counts.items():
        if (tuple(sorted(scope))!=scope or len(scope)!=4 or len(set(scope))!=4 or
                any(v not in at for v in scope) or
                any(b not in (0,1) or type(w) is not int or w<0 for b,w in pair.items())):
            raise ValueError("expected sorted distinct signed quartet scopes and integer counts")
        zero,one = pair.get(0,0),pair.get(1,0)
        floor += min(zero,one)
        if zero != one:
            masks[scope] = sum(1<<at[v] for v in scope)
            preferred[scope] = int(one>zero)
            weights[scope] = abs(one-zero)
    if supplied is None:
        order = circuit_order(masks)
    else:
        supplied = tuple(supplied)
        if len(supplied) != len(counts) or set(supplied)!=set(counts):
            raise ValueError("the supplied order must include each received scope once")
        order = tuple(scope for scope in supplied if scope in masks)
    blocks = tuple(((masks[s],preferred[s]),) for s in order)
    widths,_,_ = ranks_and_suffix(blocks)
    # A consistent system attains the signed floor under every order. The profile
    # remains observable, but only a Gaussian solve is needed even beyond the cap.
    x = linear_solve(eq for block in blocks for eq in block)
    states = 0
    if x is not None:
        optimum,method = floor,"consistent"
    elif max(widths)>width_cap:
        return Quartets(widths,0,floor,None,None,"over rank cap")
    else:
        found = minimum_bad_blocks(blocks,width_cap,weights=(weights[s] for s in order))
        x = found.exterior
        if x is None or found.widths != widths:
            raise ArithmeticError("the capped backtrace lost its measured interface")
        optimum,method = floor+found.bad,"weighted interface"
        states = sum(1<<w for w in widths)
    word = {v:(x>>i)&1 for i,v in enumerate(names)}
    if quartet_loss(counts,word) != optimum:
        raise ArithmeticError("full signed counts differ from the backtracked optimum")
    return Quartets(widths,states,floor,optimum,word,method)


@dataclass
class NativeFit:
    fit: Quartets
    original_rows: int
    costs: tuple
    words: tuple


def one_bank_native_words(printed, *, negative=False):
    """Return both perfect orientations if one polarity's signed pairs can all be opposed."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    pairs = [(a, b) for pivot, a, b in source.rows if (pivot < 0) == negative]
    exterior = forest_word(pairs)
    if parity_error(pairs, exterior):
        return ()
    for _, a, b in source.rows:
        exterior.setdefault(abs(a), 0)
        exterior.setdefault(abs(b), 0)
    pivots = {star.pivot: int(negative) for star in source.stars}
    identity = {abs(v): abs(v) for clause in printed for v in clause}
    words = []
    for flip in (0, 1):
        bits = {site: bit ^ flip for site, bit in exterior.items()}
        word, _ = lift_literal_word(printed, source.rows, decorated, identity, bits | pivots, 0)
        words.append(word)
    return tuple(words)


def fit_numbered_rows(printed, *, all_pairs=False, supplied_order=False, rank_cap=None):
    """In control mode the caller supplies first-appearance order from the recovered pivot stream."""
    printed = tuple(printed)
    source,decorated = record_from_native(printed)
    stars = {star.pivot:source.rows[30*j:30*j+30] for j,star in enumerate(source.stars)}
    names = sorted({abs(v) for _,a,b in source.rows for v in (a,b)})
    counts = bank_counts(stars,{v:(v,0) for v in names},all_pairs)
    if rank_cap is None:
        rank_cap = len(stars).bit_length()-1
    if supplied_order is True:
        supplied_order = tuple(counts)
    elif supplied_order is False:
        supplied_order = None
    fit = fit_signed_rows(counts,names,rank_cap,supplied=supplied_order)
    words,costs = [],[]
    if fit.word is not None:
        for flip in (0,1):
            raw = optimal_word(source.rows,{v:b^flip for v,b in fit.word.items()})
            full = lift_named_word(source.rows,raw,decorated)
            cost = loss(printed,full)
            if cost != loss(source.rows,raw):
                raise ArithmeticError("a private completion changed the original ternary score")
            words.append(full)
            costs.append(cost)
    return NativeFit(fit,len(source.rows),tuple(costs),tuple(words))
