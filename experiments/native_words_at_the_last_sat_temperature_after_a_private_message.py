"""Use a supplied last-cell reference draw and a fresh measured register for native SAT words."""

from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from normalized_sat_rows_from_private_quantum_messages import MeasuredAffineRows
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


class LastCellNativeWords:
    """Decode the received print once; bit j refers to checks.sites[j]."""

    def __init__(self, printed):
        self.printed = tuple(tuple(row) for row in printed)
        self.source, self.decorated, self.mapping = recover_printed_junctions(self.printed)
        self.checks = SignedFourChecks(self.source)
        self.sites = tuple(self.checks.sites)
        position = {v: i for i, v in enumerate(self.sites)}
        rows = []
        for pivot in self.checks.pivots:
            scope = {abs(lit) for lit in self.checks.slots[pivot]}
            if len(scope) != 60:
                raise ValueError("each retained candidate needs sixty distinct exterior sites")
            rows.append(sum(1 << position[v] for v in scope))
        self.rows = tuple(rows)
        self.signs = odd_target(self.checks.model.rows, self.checks.pivots)

    def restriction(self, addresses, flipped=0):
        """Select actual recovered pivot addresses and apply noise in this local order."""
        addresses = tuple(addresses)
        if len(set(addresses)) != len(addresses) or any(i < 0 or i >= len(self.rows) for i in addresses):
            raise ValueError("the retained addresses must be distinct valid pivot indices")
        if flipped < 0 or flipped.bit_length() > len(addresses):
            raise ValueError("a sign flip lies outside the retained list")
        return tuple((self.rows[i], ((self.signs >> i) ^ (flipped >> j)) & 1)
                     for j, i in enumerate(addresses))

    def complete(self, canonical_word):
        """Optimize the pivots at the actual site assignment and restore every printed name."""
        if canonical_word < 0 or canonical_word.bit_length() > len(self.sites):
            raise ValueError("the word must use the recovered named exterior")
        colors = {v: 1 + 2*((canonical_word >> j) & 1) for j, v in enumerate(self.sites)}
        loss, raw = self.checks.round_word(colors)
        word = _physical_word(self.printed, self.source, self.decorated, self.mapping, raw, loss)
        return loss, word

    def draw(self, addresses, flipped, frame, register, reference, measure, rng):
        """Return canonical sites, native score, full named word and number of program calls.

        reference(records, site_count, weight, rng) draws a canonical ordinary cold word.
        measure(rng) independently measures one fresh program bound to this same frame.
        Its outcome has the fixed register as its only influence on the uniform hot lift.
        """
        if frame < 0 or frame.bit_length() > len(self.sites):
            raise ValueError("the frame must use the recovered named exterior")
        records = self.restriction(addresses, flipped)
        register_law = MeasuredAffineRows(records, len(self.sites), register)
        weight = grid_weight(COLD_CELL)

        def translated_draw(random):
            canonical = reference(records, len(self.sites), weight, random)
            return canonical ^ frame

        translated, calls = register_law.draw(translated_draw, measure, rng)
        canonical = translated ^ frame
        loss, word = self.complete(canonical)
        return canonical, loss, word, calls
