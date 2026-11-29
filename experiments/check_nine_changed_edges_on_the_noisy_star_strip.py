"""Compare whole-star reconstruction with an independent eight-state grid calculation."""

from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_whole_star_interface_words_on_connected_strips import strip
from optimizing_whole_star_failures_on_linear_interfaces import StarInterface, native_interface_word


HEIGHT = 3
LENGTH = 20
CHANGED_EDGES = {
    (0, 0, "up"), (0, 0, "right"), (0, 1, "up"),
    (2, 1, "right"), (3, 1, "right"), (7, 0, "up"),
    (8, 1, "up"), (9, 2, "right"), (11, 0, "right"),
}


def grid_edges():
    edges = []
    for column in range(LENGTH):
        edges.extend((column, level, "up") for level in range(HEIGHT - 1))
        if column + 1 < LENGTH:
            edges.extend((column, level, "right") for level in range(HEIGHT))
    return edges


def change_exterior_signs(rows, edges):
    changed = rows.copy()
    for index, edge in enumerate(edges):
        if edge in CHANGED_EDGES:
            # Each macroedge has three 30-row segments. The pivot literal of
            # the second special row is true on the planted satisfying word.
            start = 90 * index
            row = list(rows[start + 1])
            pivot, = set(map(abs, rows[start])) & set(map(abs, row))
            exterior = next(j for j, literal in enumerate(row) if abs(literal) != pivot)
            row[exterior] *= -1
            changed[start + 1] = tuple(row)
    assert sum(before != after for before, after in zip(rows, changed)) == 9
    return changed


def grid_lower_bound(rows, edges):
    """XOR the three signed special comparisons along each subdivided edge."""
    syndrome = {}
    for i, edge in enumerate(edges):
        signed_slots = (0, 1, 30, 31, 60, 61)
        syndrome[edge] = sum(v < 0 for j in signed_slots for v in rows[90 * i + j]) % 2

    def vertical_loss(column, bits):
        return sum(
            (((bits >> level) ^ (bits >> (level + 1))) & 1) != syndrome[column, level, "up"]
            for level in range(HEIGHT - 1)
        )

    # Every failed macroedge forces a failed star on one of its three segments.
    # Minimize those failures over the eight independent bit patterns per column.
    patterns = range(1 << HEIGHT)
    costs = [vertical_loss(0, bits) for bits in patterns]
    for column in range(LENGTH - 1):
        horizontal = sum(syndrome[column, j, "right"] << j for j in range(HEIGHT))
        costs = [
            vertical_loss(column + 1, right)
            + min(costs[left] + (left ^ right ^ horizontal).bit_count() for left in patterns)
            for right in patterns
        ]
    return min(costs)


def comparison_counts(groups, word):
    failed_stars = failed_tree = failed_pairs = failed_cyclic = 0
    for i, group in enumerate(groups):
        positive, negative = [], []
        for pivot, a, b in group:
            request = 1 ^ (pivot < 0) ^ (a < 0) ^ (b < 0) ^ word[abs(a)] ^ word[abs(b)]
            bank = negative if pivot < 0 else positive
            bank.append(request)
        assert len(positive) == len(negative) == 15
        path = [bit for pair in zip(positive[:10], negative[:10]) for bit in pair]
        differences = sum(a != b for a, b in zip(path, path[1:]))
        failed_stars += differences > 0
        failed_tree += differences
        failed_pairs += sum(a != b for a in positive for b in negative)
        # Descriptive mark for this strip. The signed random-lift estimate has
        # separate hypotheses and does not enter this check.
        j, k = divmod(i % 225, 15)
        failed_cyclic += positive[j] != negative[k]
    return failed_stars, failed_tree, failed_pairs, failed_cyclic


def literal_loss(rows, word):
    return sum(all(bool(word[abs(v)]) == (v < 0) for v in row) for row in rows)


def score_native(rows, decorated):
    _, last, blocks = print_native(rows, decorated)
    rng = Random(161160 + decorated)
    gauge = [rng.randrange(2) for _ in range(last + 1)]
    formula = []
    for block in blocks:
        for clause in block:
            translated = [-v if gauge[abs(v)] else v for v in clause]
            rng.shuffle(translated)
            formula.append(tuple(translated))
    rng.shuffle(formula)
    result, word, reported = native_interface_word(formula)
    lost = literal_loss(formula, word)
    assert lost == reported and result.bad == 11 and 32 * lost < 3 * len(rows)
    return len(formula), lost, len(word)


def check():
    original, _, _ = strip(HEIGHT, LENGTH, seed=16002026, spacing=4)
    edges = grid_edges()
    rows = change_exterior_signs(original, edges)
    assert (len(edges), len(rows)) == (97, 8730)
    assert (grid_lower_bound(original, edges), grid_lower_bound(rows, edges)) == (5, 11)

    model = StarInterface(rows)
    result, word, reported = model.solve()
    assert (len(model.groups), max(result.widths), result.bad) == (291, 3, 11)
    assert reported == literal_loss(rows, word) == 385
    counts = comparison_counts(model.groups.values(), word)
    assert counts == (11, 98, 18647, 66)

    native = [score_native(rows, decorated) for decorated in (False, True)]
    assert native == [(165870, 347, 95154), (218250, 355, 121344)]
    print("Failed stars, tree marks, all-pair marks, cyclic marks", counts)
    print("Native clauses, failed clauses, assigned sites", native)


if __name__ == "__main__":
    check()
