"""Puncture just the rows which touch an even exterior mark and round their free sites."""

from collections import defaultdict

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from graphic_row_syndromes_on_signed_pivot_clauses import word_with_parities
from hidden_even_exterior_marks_on_expanding_pivots import kernel_words,star_matrix
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,odd_target
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def fill_marked(rows,raw,marked):
    """Minimize the fair conditional mean one free bit at a time, then optimize pivots."""
    fixed = {v:b for v,b in raw.items() if v not in marked}
    incident = defaultdict(list)
    for row in rows:
        for lit in row[1:]:
            if abs(lit) in marked:
                incident[abs(lit)].append(row)
    def quarter_loss(row):
        unknown = 0
        for lit in row:
            v = abs(lit)
            if v not in fixed:
                unknown += 1
            elif fixed[v]^(lit<0):
                return 0
        return 1<<(2-unknown)
    for v,affected in sorted(incident.items()):
        fixed[v] = 0
        cost_zero = sum(quarter_loss(r) for r in affected)
        fixed[v] = 1
        cost_one = sum(quarter_loss(r) for r in affected)
        fixed[v] = int(cost_one<cost_zero)
    return optimal_word(rows,fixed)


def construct(rows,budget_power=1):
    grouped = role_rows(rows)
    exterior,star_masks = star_matrix(grouped)
    ordered = tuple(row for group in grouped.values() for row in group)
    names,masks,_,_ = form_basis(ordered)
    labels = tuple(map(odd_target,ordered))
    bits = {v:1<<i for i,v in enumerate(exterior)}
    pairs = [bits[abs(a)]|bits[abs(b)] for _,a,b in ordered]
    for mark in sorted(kernel_words(star_masks,budget_power),key=int.bit_count):
        counts = [(m&mark).bit_count() for m in pairs]
        keep = [i for i,k in enumerate(counts) if k==0]
        try:
            raw = word_with_parities(names,[masks[i] for i in keep],[labels[i] for i in keep])
        except ArithmeticError:
            continue
        selected = {v for v,b in bits.items() if b&mark}
        word = fill_marked(ordered,raw,selected)
        score = loss(ordered,word)
        one,two = counts.count(1),counts.count(2)
        if 4*score>2*one+two:
            raise ArithmeticError("conditional filling exceeded its fair loss budget")
        if 32*score<3*len(ordered):
            return word,selected,one,two,score
    return None


def construct_printed(printed,budget_power=1):
    source,decorated,mapping = recover_printed_junctions(printed)
    answer = construct(source,budget_power)
    if answer is None:
        return None
    raw,marks,one,two,score = answer
    return _physical_word(printed,source,decorated,mapping,raw,score),len(marks),one,two,score
