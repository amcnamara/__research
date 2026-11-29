"""Recover a perfect named word in a supplied fiber of the unsigned whole-star checks."""

from collections import defaultdict
from itertools import combinations

from conditional_implication_moments import solve_gf2
from hidden_even_exterior_marks_on_expanding_pivots import star_matrix
from interpolating_a_basis_of_the_original_pivot_parities import insert, odd_target
from reconciling_local_words_at_balanced_pivots import BinaryMenus
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


class StarChecks:
    """One check per pivot, with an independent subset in received pivot-name order."""

    def __init__(self, clauses, half=15):
        self.model = ExteriorComponents(clauses, half)
        if not self.model.pivots:
            raise ValueError("expected at least one balanced pivot")
        grouped = defaultdict(list)
        for row in self.model.rows:
            grouped[abs(row[0])].append(row)
        self.names, self.masks = star_matrix(grouped)
        self.target = {p: sum(map(odd_target, rows)) % 2 for p, rows in grouped.items()}
        echelon = {}
        self.basis = []
        for p in sorted(grouped):
            rank = len(echelon)
            insert(echelon, self.masks[p], 0)
            if len(echelon) > rank:
                self.basis.append(p)
        if len(self.names) - len(echelon) != len(self.model.sites):
            raise ValueError("the star kernel contains more than the visible pair components")

    def errors(self, word):
        """These named check discrepancies are invariant under raw variable gauges."""
        bits = sum(word[v] << i for i, v in enumerate(self.names))
        return {p: self.target[p] ^ ((bits & mask).bit_count() % 2)
                for p, mask in self.masks.items()}

    def perfect_word(self, errors):
        """Allow all check discrepancies or just the bits on this object's row basis."""
        keys = set(errors)
        if keys != self.model.pivots and keys != set(self.basis):
            raise ValueError("supply all pivot checks or exactly the selected basis")
        if any(bit not in (0, 1) for bit in errors.values()):
            raise ValueError("expected binary check discrepancies")
        packed = solve_gf2((self.masks[p], self.target[p] ^ bit) for p, bit in errors.items())
        if packed is None:
            return None
        exterior = {v: (packed >> i) & 1 for i, v in enumerate(self.names)}
        menus = {}
        for component, sites in self.model.sites.items():
            center = tuple(exterior[v] for v in sites)
            menus[component] = (center, tuple(1 - b for b in center))
        word = BinaryMenus(self.model, menus).perfect_word()
        if word is not None:
            actual = self.errors(word)
            if any(actual[p] != bit for p, bit in errors.items()):
                raise ArithmeticError("the reconstructed word left its supplied fiber")
        return word

    def sparse_word(self, max_errors):
        """Try each basis pattern of weight at most the specified nonnegative bound."""
        if type(max_errors) is not int or max_errors < 0:
            raise ValueError("expected a nonnegative integer bound on basis errors")
        for weight in range(min(max_errors, len(self.basis)) + 1):
            for changed in combinations(self.basis, weight):
                errors = dict.fromkeys(self.basis, 0)
                errors.update(dict.fromkeys(changed, 1))
                word = self.perfect_word(errors)
                if word is not None:
                    return word
        return None


def native_word(printed, *, errors=None, max_errors=None):
    """Supply all errors by physical pivot names, or search an input-only basis budget."""
    if (errors is None) == (max_errors is None):
        raise ValueError("specify either the full check discrepancies or a search bound")
    printed = tuple(printed)
    source, decorated, mapping = recover_printed_junctions(printed)
    checks = StarChecks(source)
    if errors is None:
        word = checks.sparse_word(max_errors)
    else:
        external = {p: abs(mapping[p]) for p in checks.model.pivots}
        if set(errors) != set(external.values()):
            raise ValueError("expected one discrepancy for every observed physical pivot")
        word = checks.perfect_word({p: errors[name] for p, name in external.items()})
    if word is None:
        return None
    return _physical_word(printed, source, decorated, mapping, word, 0)
