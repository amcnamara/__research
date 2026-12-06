"""Exact ordinary first-fiber sampler from the amplifier's received affine rows."""

from fractions import Fraction

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from random_column_bases_on_affine_sat import columns_of
from synthesizing_pauli_clause_updates import parity
from trellis_for_affine_path_evidence import SyndromeTrellis, checked_order, profile, row_connected_order


class BufferedErrorTrellis:
    """Condition independent row errors on attainability, then uniformly fill the free sites."""

    def __init__(self, fibers, frame, weight, *, order=None, width_limit=None):
        w = Fraction(weight)
        if not 0 < w <= 1 or frame < 0 or frame.bit_length() > fibers.sites:
            raise ValueError("expected a valid named frame and a positive thermal weight at most one")
        self.weight = w
        self.fixed_word = frame & fibers.pinned
        free = ((1 << fibers.sites)-1) ^ fibers.pinned
        signed = tuple(fibers.records)
        rows = [mask for mask,_ in signed]
        self.offset = sum((sign ^ parity(mask & self.fixed_word)) << j for j,(mask,sign) in enumerate(signed))
        self.echelon, relations = fundamental([mask & free for mask in rows])
        self.pivots = tuple(sorted(self.echelon))
        self.free_bits = tuple(1 << i for i in indices(free) if i not in self.echelon)
        equations = [(relation,parity(relation & self.offset)) for relation in relations]
        length = len(rows)
        if order is None:
            # The original incidence graph is still visible when a buffer collapses distant vertices.
            columns = columns_of(equations,length)
            candidates = [tuple(range(length)),row_connected_order(columns),row_connected_order(rows)]
            order = min(candidates,key=lambda candidate:max(profile(columns,candidate)[0]))
        else:
            order = checked_order(order,length)
        self.trellis = SyndromeTrellis(length,equations,w/(1+w),order,width_limit)

    @property
    def partition(self):
        """Sum of w^errors on the first fiber, including all fixed row costs and free multiplicities."""
        return ((1 << len(self.free_bits)) * (1+self.weight)**len(self.trellis.order)
                * self.trellis.probability)

    def lift(self, errors, choices):
        """Lift a feasible received error word with specified bits on the nonpivot free sites."""
        length = len(self.trellis.order)
        if not 0 <= errors < 1 << length or not 0 <= choices < 1 << len(self.free_bits):
            raise ValueError("row errors or free-site coordinates exceed their declared length")
        syndrome = self.trellis.rhs
        for i in indices(errors):
            syndrome ^= self.trellis.columns[i]
        if syndrome:
            raise ValueError("the error word has no preimage on this buffered fiber")
        target = self.offset ^ errors
        word = row_sum(self.free_bits,choices)
        for site in self.pivots:
            row, combination = self.echelon[site]
            if parity(row & word) != parity(combination & target):
                word |= 1 << site
        return self.fixed_word | word

    def draw(self, rng):
        return self.lift(self.trellis.draw(rng),rng.getrandbits(len(self.free_bits)))


def trellis_reference(fibers, frame, weight, rng, *, order=None, width_limit=None):
    """Exact reference callback for the ordinary native_sample and draw_at_frame entries."""
    return BufferedErrorTrellis(fibers,frame,weight,order=order,width_limit=width_limit).draw(rng)
