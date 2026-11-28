"""Draw and check an information-set word for the seven-syndrome SAT evidence."""

from collections import Counter

from reading_one_affine_path_syndrome import evidence, loss
from readout_frontier import basis_insert
from tangent_words_for_cubic_syndromes import solve


def greedy_indices(vectors, order):
    pivots = {}
    return tuple(i for i in order if basis_insert(pivots, vectors[i]))


def columns_of(rows, width):
    columns = [0] * width
    for row_index, (mask, _) in enumerate(rows):
        while mask:
            bit = mask & -mask
            columns[bit.bit_length() - 1] |= 1 << row_index
            mask ^= bit
    return columns


def coordinate_forms(clauses):
    """The affine form (old-variable mask, offset) of each syndrome coordinate."""
    forms = []
    for clause in clauses:
        for subset in range(1, 8):
            mask, offset = 0, 1
            for j, literal in enumerate(clause):
                if subset & (1 << j):
                    mask ^= 1 << (abs(literal) - 1)
                    offset ^= literal < 0
            forms.append((mask, offset))
    return forms


def primal_word(rows, columns, order, nonbasis_ones=0):
    """Run the column rule on the printed equations and solve the pivot bits."""
    chosen = greedy_indices(columns, order)
    pivot_mask = sum(1 << i for i in chosen)
    if nonbasis_ones < 0 or nonbasis_ones >> len(columns) or nonbasis_ones & pivot_mask:
        raise ValueError("Requested ones must be on nonbasis coordinates")
    equations = [(mask & pivot_mask, rhs ^ ((mask & nonbasis_ones).bit_count() & 1))
                 for mask, rhs in rows]
    pivot_word = solve(equations)
    if pivot_word is None:
        raise ValueError("Inconsistent affine equations")
    return pivot_word | nonbasis_ones, chosen


def old_from_information_set(forms, indices, nonbasis_ones=0):
    equations = [(forms[i][0], forms[i][1] ^ ((nonbasis_ones >> i) & 1))
                 for i in indices]
    return solve(equations)


def read_old_singletons(clauses, word):
    values = {}
    for j, clause in enumerate(clauses):
        for position, literal in enumerate(clause):
            site = abs(literal) - 1
            coordinate = 7 * j + (1 << position) - 1
            value = 1 ^ ((word >> coordinate) & 1) ^ (literal < 0)
            if values.setdefault(site, value) != value:
                raise ValueError("Unequal decoded copies of an old variable")
    return sum(bit << site for site, bit in values.items())


def random_basis_draw(clauses, rng):
    """Return the decoded old assignment, its literal loss and the syndrome word."""
    rows = evidence(clauses)
    columns = columns_of(rows, 7 * len(clauses))
    order = list(range(len(columns)))
    rng.shuffle(order)
    word, _ = primal_word(rows, columns, order)
    old = read_old_singletons(clauses, word)
    return old, loss(clauses, old), word


def edge_cells(edges, gauge=0):
    """One seven-corner cell per edge of a loopless graph on zero-based sites."""
    clauses = []
    backbone = 3 * len(edges) + 1
    for i, (u, v) in enumerate(edges):
        if u == v:
            raise ValueError("A connector needs two distinct backbone sites")
        a, b, c = 3*i+1, 3*i+2, 3*i+3
        for corner in range(1, 8):
            clauses.append(tuple(-lit if corner >> j & 1 else lit
                                 for j, lit in enumerate((a, b, c))))
        clauses.append((-a, backbone + u, -(backbone + v)))
    return [tuple(-lit if gauge >> (abs(lit)-1) & 1 else lit for lit in clause)
            for clause in clauses]


def singleton_majority(clauses):
    """Choose the value satisfying the most singleton preferences at each site."""
    net = Counter()
    for clause in clauses:
        for literal in clause:
            net[abs(literal)-1] += 1 if literal > 0 else -1
    return sum(1 << site for site, count in net.items() if count > 0)
