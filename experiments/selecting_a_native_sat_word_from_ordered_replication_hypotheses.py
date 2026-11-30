"""Verify candidate complete words on one numbered SAT input with hidden replication."""

from dataclasses import dataclass

from eliminating_signed_quartets_on_a_numbered_sat_quotient import (
    EliminationWidthExceeded, eliminate_quartets, minimum_degree_order, opposite_positive_pairs,
)
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from weak_starts_from_the_signed_pivot_pair_quotient import signed_type_counts


@dataclass
class VerifiedWord:
    length: int | None
    method: str
    flip: int
    marks: int | None
    failures: int
    original_rows: int
    assignment: dict

    @property
    def passes(self):
        return 32*self.failures < 3*self.original_rows


def _verified(printed, source, decorated, raw, length, method, flip, marks):
    failures = loss(source.rows,raw)
    full = lift_named_word(source.rows,raw,decorated)
    if loss(printed,full) != failures:
        raise ArithmeticError("verified physical loss differs from its literal original loss")
    return VerifiedWord(length,method,flip,marks,failures,len(source.rows),full)


def checked_candidates(printed, *, state_power=3, lengths=None):
    """Yield independent verifications, including failed candidates, for the same print."""
    if type(state_power) is not int or state_power < 1:
        raise ValueError("state_power must be a positive integer")
    printed = tuple(printed)
    source,decorated = record_from_native(printed)
    zero = {abs(v):0 for row in source.rows for v in row}
    if not loss(source.rows,zero):
        yield _verified(printed,source,decorated,zero,None,"zero",0,None)
        return
    marks = []
    for star in source.stars:
        left = source.rows[star.positive_row][1:]
        right = source.rows[star.negative_row][1:]
        terms = left+right
        marks.append((tuple(map(abs,terms)),1 ^ (sum(v<0 for v in terms) % 2),1))
    number = len(source.stars)
    limit = state_power*(number.bit_length()-1)
    if lengths is None:
        lengths = (k for k in range(1,number+1) if number % k == 0)
    names = sorted({abs(v) for _,a,b in source.rows for v in (a,b)})

    for length,quotient in full_block_quotients(source,lengths):
        coords = quotient.coordinates
        try:
            counts = signed_type_counts(coords,marks)
        except ValueError:
            continue
        cut = fit_measured_cuts(counts,max(1,limit))
        def verified_pair(word, measured, method):
            exterior = {v:word.get(coords[v][0],0)^coords[v][1] for v in names}
            direct = sum(weight for sites,b,weight in marks if sum(exterior[v] for v in sites) % 2 != b)
            if direct != measured:
                raise ArithmeticError("a fitted quotient changed the raw measured loss")
            for flip in (0,1):
                raw = optimal_word(source.rows,{v:b^flip for v,b in exterior.items()})
                yield _verified(printed,source,decorated,raw,length,method,flip,direct)
        passing_cut = False
        for candidate in verified_pair(cut.word,cut.measured_loss,"measured cut"):
            passing_cut |= candidate.passes
            yield candidate
        if not passing_cut:
            sites = {coords[v][0] for v in names}
            order = minimum_degree_order(counts,sites)
            try:
                exact = eliminate_quartets(counts,order,limit)
            except EliminationWidthExceeded:
                pass
            else:
                for candidate in verified_pair(exact.word,exact.loss,"minimum degree"):
                    passing_cut |= candidate.passes
                    yield candidate
            if not passing_cut:
                equations = []
                for p,a,b in source.rows:
                    if p > 0:
                        va,ga = coords[abs(a)]
                        vb,gb = coords[abs(b)]
                        equations.append((va,vb,1 ^ ga ^ gb ^ (a<0) ^ (b<0)))
                section = opposite_positive_pairs(sites,equations,counts,require_floor=False)
                if section is not None:
                    word, measured = section
                    yield from verified_pair(word,measured,"opposite positive pairs")


def first_passing_word(printed, **options):
    return next((candidate for candidate in checked_candidates(printed,**options) if candidate.passes),None)
