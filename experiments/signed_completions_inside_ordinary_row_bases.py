"""Satisfiable signed ORs with a perfect sign-informed basis and blind basis controls."""

from fractions import Fraction
from itertools import product
from random import SystemRandom

from girth_in_the_truth_heat_bath_barrier import ball
from odd_bases_on_signed_source_clauses import greedy_basis


LATIN_FIVE_SCOPES = tuple((1+i, 6+j, 11+(i+j)%5) for i, j in product(range(5), repeat=2))


def high_girth_rank_scopes(part_size, degree, girth, packs=32):
    """Build connected three-partite rows, disjoint independent sets, then maximal density."""
    if part_size < 1 or part_size % 2 == 0 or degree < 2 or girth < 1 or packs < 1:
        raise ValueError("use positive odd part size, degree at least two, and positive girth and packs")
    starts = tuple(1+i*part_size for i in range(3))
    parts = tuple(range(start, start+part_size) for start in starts)
    primal = [set() for _ in range(1+3*part_size)]
    occurrences = [0]*len(primal)
    rows = []

    def add(row):
        rows.append(tuple(row))
        for site in row:
            occurrences[site] += 1
            primal[site].update(other for other in row if other != site)

    # A loose three-partite path covers every site and uses at most two occurrences.
    head = list(starts)
    next_site = [v+1 for v in head]
    add(head)
    for step in range(3*((part_size-1)//2)):
        for part in range(3):
            if part != step % 3:
                head[part] = next_site[part]
                next_site[part] += 1
        add(head)

    radius = max(1, girth//2-1)
    independent_sets = []
    for stage in range(packs+1):
        pivots = {}
        chosen = []
        for row in product(*parts):
            if any(occurrences[v] >= degree for v in row):
                continue
            a, b, c = row
            first = ball(primal, a, radius)
            if b in first or c in first or c in ball(primal, b, radius):
                continue
            if stage < packs:
                mask = sum(1 << (v-1) for v in row)
                while mask and mask.bit_length() in pivots:
                    mask ^= pivots[mask.bit_length()]
                if not mask:
                    continue
                pivots[mask.bit_length()] = mask
                chosen.append(len(rows))
            add(row)
        if stage < packs:
            independent_sets.append(tuple(chosen))
    return tuple(rows), tuple(independent_sets)


def signed_corners(scopes, corners):
    if len(scopes) != len(corners) or any(c not in range(1, 7) for c in corners):
        raise ValueError("each row needs one of the six mixed false corners")
    return tuple(tuple(-v if c >> i & 1 else v for i, v in enumerate(row))
                 for row, c in zip(scopes, corners))


def plant_zero_basis(scopes, corners):
    """Make a minimum number of row-sign changes so that a full basis contains zero."""
    rows = signed_corners(scopes, corners)
    zero = [i for i, c in enumerate(corners) if c.bit_count() == 1]
    one = [i for i, c in enumerate(corners) if c.bit_count() == 2]
    basis = greedy_basis(rows, zero+one)
    edited = tuple(i for i in basis if corners[i].bit_count() == 2)
    repaired = list(corners)
    for i in edited:
        repaired[i] &= repaired[i]-1
    return tuple(repaired), basis, edited


def draw_repaired_signing(scopes, max_changes, rng=None):
    """Exact conditional mixed-corner generator used in the unsigned-library theorem."""
    if max_changes < 0:
        raise ValueError("the sign-change budget must be nonnegative")
    rng = SystemRandom() if rng is None else rng
    while True:
        corners = tuple(rng.randrange(1, 7) for _ in scopes)
        repaired, basis, edited = plant_zero_basis(scopes, corners)
        if len(edited) <= max_changes:
            return signed_corners(scopes, repaired), basis, edited


def conditional_library_choices(bad, library):
    """Derandomize independent finite cell options for a supplied menu of basis sequences.

    bad[local_basis][option] is 0 or 1. Repeated options retain their multiplicity.
    The returned choices minimize the conditional expectation of the sum of
    2**(bad cell count) over the supplied sequences, one cell at a time.
    """
    if not bad or not library:
        raise ValueError("supply cell options and at least one basis sequence")
    length, options = len(library[0]), len(bad[0])
    if (not options or any(len(row) != options or any(x not in (0, 1) for x in row) for row in bad)
            or any(len(seq) != length or any(i not in range(len(bad)) for i in seq)
                   for seq in library)):
        raise ValueError("the local bad-event table and library must have compatible dimensions")
    factors = [1+Fraction(sum(row), options) for row in bad]
    weights = [Fraction(1) for _ in library]
    for j, seq in enumerate(library):
        for b in seq:
            weights[j] *= factors[b]
    selected = []
    for i in range(length):
        for j, seq in enumerate(library):
            weights[j] /= factors[seq[i]]
        def score(option):
            return sum(w*(1+bad[seq[i]][option]) for w, seq in zip(weights, library))
        option = min(range(options), key=score)
        selected.append(option)
        for j, seq in enumerate(library):
            weights[j] *= 1+bad[seq[i]][option]
    return tuple(selected)


def latin_five_fixture():
    corners = (1,1,3,1,3, 3,1,3,1,3, 3,3,2,3,5, 1,1,3,5,2, 1,1,1,3,1)
    return signed_corners(LATIN_FIVE_SCOPES, corners)


def trap_latin_basis(basis):
    """Sign the same 25 scopes against any prescribed full row basis."""
    scopes = LATIN_FIVE_SCOPES
    basis = tuple(basis)
    if (len(basis) != 13 or any(i not in range(25) for i in basis)
            or len(greedy_basis(scopes, basis)) != 13):
        raise ValueError("expected a full 13-row basis of the cyclic Latin square of order five")
    unused = [j for j in range(25) if j not in basis]
    shifts = (0, 3, 5, 6)
    for word in range(1 << 15):
        local = [sum(((word >> (v-1)) & 1) << i for i, v in enumerate(row)) for row in scopes]
        possible = [[j for j in unused if (local[j] ^ h) not in (0, 7)] for h in shifts]
        if min(map(len, possible)) >= 3:
            break
    else:
        raise AssertionError("no word meets the proved mixed-corner quotas")
    match = {}

    def assign(slot, seen):
        for j in possible[slot//3]:
            if j in seen:
                continue
            seen.add(j)
            if j not in match or assign(match[j], seen):
                match[j] = slot
                return True
        return False

    for slot in range(12):
        if not assign(slot, set()):
            raise AssertionError("the four mixed-corner neighborhoods violate Hall's condition")
    corners = [1 if val.bit_count() % 2 == 0 else 3 for val in local]
    for j, slot in match.items():
        corners[j] = local[j] ^ shifts[slot//3]
    return signed_corners(scopes, corners)
