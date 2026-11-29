"""Translate a passing exterior by t-wise uniform named bits with one common seed."""

from finite_ring_quotient_jets import irreducible_polynomials
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from witness_pencils import gf_mul


def site_masks(maximum, order):
    if maximum < 1 or not 1 <= order <= maximum:
        raise ValueError("the independence order must be a positive supported word length")
    width = maximum.bit_length()
    modulus = next(p for p in irreducible_polynomials(width) if p.bit_length() == width+1)
    half = order//2
    columns = []
    for address in range(1, maximum+1):
        column = (order % 2) << (width*half)
        odd = address
        square = gf_mul(address, address, modulus)
        for j in range(half):
            column |= odd << (width*j)
            odd = gf_mul(odd, square, modulus)
        columns.append(column)
    return columns, width*half + order % 2


def translated_word(model, reference, columns, seed):
    exterior = {}
    for sites in model.sites.values():
        if len(sites) > len(columns):
            raise ValueError("insufficient named columns for this component")
        for site, column in zip(sites, columns):
            exterior[site] = reference[site] ^ ((seed & column).bit_count() % 2)
    return optimal_word(model.rows, exterior)
