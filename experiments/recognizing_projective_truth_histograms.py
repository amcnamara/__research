"""Recognize the complete projective four-bin histogram on arbitrary proper prints at short width."""

from fractions import Fraction

from sampling_signed_projective_line_quartets import COLD, ProjectiveQuartetLaw, consistent_section


def recognize_projective_profile(rows, dimension, *, decorated=False, t=COLD):
    """Return the native law on equality and None on inequality in the stated width range."""
    if type(dimension) is not int or dimension < 7:
        raise ValueError("the histogram recognition theorem requires dimension at least seven")
    rows = tuple(tuple(row) for row in rows)
    if any(len(row) != 3 or any(type(v) is not int or not v for v in row)
           or len({abs(v) for v in row}) != 3 for row in rows):
        raise ValueError("expected proper three-literal clauses")
    t = Fraction(t)
    if not 0 < t <= 1:
        raise ValueError("expected a positive activity at most one")
    if dimension > (3*len(rows)+1).bit_length():
        return None
    p = (1 << dimension)-1
    active = {abs(lit) for row in rows for lit in row}
    if len(active) > p:
        raise ValueError("histogram recognition requires at most the original number of active names")
    if len(active) != p or len(rows)*3 != 2*p*(p-1):
        return None
    try:
        model = ProjectiveQuartetLaw(rows, decorated, t)
    except ValueError:
        return None
    if model.minimum is None:
        return model if consistent_section(model.geometry, model.signs) is not None else None
    return model if model.minimum == 0 else None
