"""Use the unsigned star incidence kernel to find a scattered set of erasable stars."""

from exterior_pair_waves_before_pivot_repair import role_rows
from reading_two_edge_cuts_for_a_near_odd_pivot_word import first_punctured_word
from recovering_signed_five_row_paths import recover_printed_junctions
from shared_quantum_phases import homogeneous_kernel
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def star_matrix(grouped):
    names = sorted({abs(x) for rows in grouped.values() for _,a,b in rows for x in (a,b)})
    bit = {v:1<<i for i,v in enumerate(names)}
    return names,{v:sum(bit[abs(x)] for _,a,b in rows for x in (a,b))
                  for v,rows in grouped.items()}


def kernel_words(masks,budget_power):
    if not isinstance(budget_power,int) or budget_power<0:
        raise ValueError("expected an integer enumeration exponent")
    yield 0
    basis = homogeneous_kernel(max(m.bit_length() for m in masks.values()),tuple(masks.values()))
    if 1<<len(basis)>2*len(masks)**budget_power:
        return
    word = 0
    for i in range(1,1<<len(basis)):
        word ^= basis[(i & -i).bit_length()-1]
        yield word


def construct(rows,budget_power=1):
    """Use at most O(P**budget_power) kernel words and verify each returned assignment."""
    grouped = role_rows(rows)
    _,masks = star_matrix(grouped)
    candidates = (frozenset(v for v,mask in masks.items() if word&mask)
                  for word in kernel_words(masks,budget_power))
    return first_punctured_word(grouped,candidates)


def construct_printed(printed,budget_power=1):
    source,decorated,mapping = recover_printed_junctions(printed)
    answer = construct(source,budget_power)
    if answer is None:
        return None
    raw,erased,missed = answer
    return _physical_word(printed,source,decorated,mapping,raw,missed),len(erased),missed
