"""Mark one observed positive/negative row pair per pivot and decode a supplied sparse profile."""

from random import SystemRandom

from conditional_implication_moments import solve_gf2
from exterior_pair_waves_before_pivot_repair import role_rows
from interpolating_opposite_row_differences_on_the_near_odd_source import CrossRowSampler
from recovering_signed_five_row_paths import recover_printed_junctions
from repeated_star_parities_in_the_signed_socket_lift import regularized_rows
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def exterior_pair(row):
    return tuple(sorted(map(abs, row[1:])))


def row_marks(rows, *, compiled=False, rng=None, designation=None):
    """Keep the compiler's pivot and row order for its cyclic schedule, or draw fresh received tags."""
    groups = role_rows(rows, designation)
    rng = SystemRandom() if rng is None else rng
    result = {}
    for j, (p, star) in enumerate(groups.items()):
        address = j % 225 if compiled else rng.randrange(225)
        first, second = divmod(address, 15)
        left = [row for row in star if row[0] > 0]
        right = [row for row in star if row[0] < 0]
        result[p] = (exterior_pair(left[first]), exterior_pair(right[second]))
    return result


def tagged_regularized_rows(stars, rng=None, *, separated=False, replication_power=4):
    rows = tuple(regularized_rows(stars, rng, separated=separated, replication_power=replication_power))
    return rows, row_marks(rows, compiled=True)


def rename_marks(marks, mapping):
    return {abs(mapping[p]): tuple(tuple(sorted(abs(mapping[v]) for v in edge)) for edge in pair)
            for p, pair in marks.items()}


class MarkedComparisons:
    def __init__(self, rows, marks, designation=None):
        rows = tuple(rows)
        groups = role_rows(rows, designation)
        if set(marks) != set(groups):
            raise ValueError("each pivot must have exactly one marked comparison")
        self.sampler = CrossRowSampler(rows, set(groups))
        self.probes = {}
        for j, (p, star) in enumerate(groups.items()):
            marked = {tuple(sorted(edge)) for edge in marks[p]}
            sides = [[exterior_pair(row) for row in star if (row[0] < 0) == negative]
                     for negative in (False, True)]
            positions = [[i for i, edge in enumerate(side) if edge in marked] for side in sides]
            if len(marked) != 2 or any(len(indices) != 1 for indices in positions):
                raise ValueError("a marked comparison needs one observed exterior pair in each bank")
            address = 225*j + 15*positions[0][0]+positions[1][0]
            self.probes[p] = self.sampler.equation(address)
        self.ordered = tuple(self.probes.values())

    def profile(self, word):
        packed = sum(word[v] << i for i, v in enumerate(self.sampler.names))
        return {p: (packed & mask).bit_count()%2 ^ target for p, (mask, target) in self.probes.items()}

    def decode(self, discrepancies):
        if discrepancies.keys() != self.probes.keys() or any(b not in (0, 1) for b in discrepancies.values()):
            raise ValueError("supply one marked-check discrepancy for every received pivot")
        packed = solve_gf2((mask, target ^ discrepancies[p]) for p, (mask, target) in self.probes.items())
        return None if packed is None else self.sampler.score(packed)

    def interpolate(self, indices):
        packed = solve_gf2(self.ordered[i] for i in indices)
        return None if packed is None else self.sampler.score(packed)


def native_profile_word(printed, marks, discrepancies):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    inverse = {abs(name): v for v, name in mapping.items()}
    internal = rename_marks(marks, inverse)
    checks = MarkedComparisons(rows, internal, set(internal))
    if set(discrepancies) != set(marks):
        raise ValueError("the supplied profile must use the physical marked pivot names")
    answer = checks.decode({inverse[p]: bit for p, bit in discrepancies.items()})
    if answer is None:
        return None
    word = _physical_word(printed, rows, decorated, mapping, answer.word, answer.errors)
    return word, answer.errors
