"""Lift signed forbidden colors through small supports of the measured binary row space."""

from itertools import combinations

from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits, received_fork_pair
from binary_column_base_packing import LinearBasis, set_bits
from binary_coordinates_of_unmarked_quaternary_lines import binary_sheet_coordinates
from css_regular_recognition import linear_solve
from minimum_normal_coordinates_on_signed_fork_rings import read_domains
from reading_cubic_flows_without_marked_vertex_planes import unmarked_flow_numbered_pair


def dependency_columns(columns):
    """Return a binary check matrix for row-space support on this restriction."""
    span = LinearBasis()
    checks = [0] * len(columns)
    dimension = 0
    for index, column in enumerate(columns):
        residual, expression = span.reduce(column)
        if residual:
            span.insert(column, index)
        else:
            for j in set_bits(expression | (1 << index)):
                checks[j] |= 1 << dimension
            dimension += 1
    return checks


def extension_support(columns, marks):
    checks = dependency_columns(columns)
    by_check = {}
    for i, value in enumerate(checks):
        if not value:
            return (i,)
        if value in by_check:
            return (by_check[value], i)
        by_check[value] = i

    pairs = {}
    for i, j in combinations(range(len(columns)), 2):
        syndrome = checks[i] ^ checks[j]
        if syndrome in by_check:
            return (i, j, by_check[syndrome])
        key = (columns[i] ^ columns[j], syndrome)
        gain = marks[columns[i]] ^ marks[columns[j]]
        previous = pairs.get(key)
        if previous is None:
            pairs[key] = (i, j, gain)
        elif previous[2] != gain:
            return (*previous[:2], i, j)
    return None


def signed_color_functionals(marks, record=None):
    """Remove certifiably extendible blocks and return both linear functionals in the input basis."""
    columns = sorted(marks)
    if any(h <= 0 or marks[h] not in range(4) for h in columns):
        raise ValueError("expected nonzero measured columns with one two-bit forbidden color")
    stack = []
    while columns:
        chosen = extension_support(columns, marks)
        if chosen is None:
            raise ValueError("no signed extension support of size at most four remains")
        removed = tuple(columns[i] for i in chosen)
        group = set(removed)
        functional = linear_solve((h, int(h in group)) for h in columns)
        if functional is None:
            raise ArithmeticError("the returned support violates a measured binary dependency")
        stack.append((removed, functional))
        columns = [h for h in columns if h not in group]

    first = second = 0
    for removed, functional in reversed(stack):
        forbidden = {marks[h] ^ ((h & first).bit_count() & 1)
                     ^ (((h & second).bit_count() & 1) << 1) for h in removed}
        shift = next((g for g in range(4) if g not in forbidden), None)
        if shift is None:
            raise ArithmeticError("the saved signed block forbids every extension")
        if shift & 1:
            first ^= functional
        if shift & 2:
            second ^= functional
    if record is not None:
        record["supports"] = tuple(len(group) for group, _ in stack)
    return first, second


def measured_color_solution(equations, holes, solve_colors, record=None):
    """Recover the two common binary coordinates and transport a verified colored solution back."""
    sheets = binary_sheet_coordinates(holes)
    colors = {}
    rays_by_plane = {p: (h, rays) for p,h,rays in zip(sheets.planes,sheets.columns,sheets.rays,strict=True)}
    for hole in holes:
        h, (a, b) = rays_by_plane[tuple(sorted(hole))]
        if hole[a] ^ hole[b] != hole[a ^ b]:
            raise ValueError("a marked point must give consistent values on its three directions")
        mark = hole[a] | (hole[b] << 1)
        if colors.setdefault(h, mark) != mark:
            raise ValueError("the same measured plane has several distinct forbidden colors")
    first, second = solve_colors(colors, record)
    constraints = list(equations)
    for h,(a,b) in zip(sheets.columns,sheets.rays,strict=True):
        constraints.extend(((a, (h & first).bit_count() & 1), (b, (h & second).bit_count() & 1)))
    solution = linear_solve(constraints)
    if solution is None or any(all((solution & a).bit_count() % 2 == b for a,b in hole.items())
                               for hole in holes):
        raise ArithmeticError("the colored binary representation did not lift to the signed clauses")
    if record is not None:
        record.update(classes=len(colors), rank=max(colors,default=0).bit_length(),
                      rotation_nullity=sheets.rotation_nullity)
    return solution


def cocircuit_solution(equations, holes, record=None):
    return measured_color_solution(equations, holes, signed_color_functionals, record)


def cocircuit_fork_assignment(formula, record=None):
    data = read_domains(formula)
    if data is None:
        return None
    names, fixed, equations, holes = data
    return lift_fork_bits(formula, names, fixed, cocircuit_solution(equations, holes, record))


def cocircuit_fork_word(counts, record=None):
    return extend_fork_assignment(counts, lambda f: cocircuit_fork_assignment(f, record))


def cocircuit_numbered_pair(printed, repetitions):
    printed = tuple(printed)
    pair = received_fork_pair(printed, repetitions, cocircuit_fork_word, "signed circuit and cocircuit blocks")
    if not max(pair.costs):
        return pair
    prior = unmarked_flow_numbered_pair(printed, repetitions)
    return min((prior, pair), key=lambda p: (max(p.costs), sum(p.costs)))


def packed_calibrated_words(wire, fits):
    """Yield named words fitted on physical or recovered signed quotient coordinates."""
    from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients
    from ordered_connected_words_from_weighted_signed_cuts import VerifiedPair, block_lengths
    from reading_signed_sat_multiplicities_with_two_calibrated_banks import exterior_at_local_labels, read_packet

    stars = {s.pivot: wire.raw.rows[30*i:30*(i+1)] for i,s in enumerate(wire.raw.stars)}
    sites = {abs(v) for _,a,b in wire.raw.rows for v in (a,b)}
    def charts():
        yield None, {v: (v, 0) for v in sites}
        for length, quotient in full_block_quotients(wire.raw, block_lengths(len(stars))):
            yield length, quotient.coordinates
    for length, coords in charts():
        try:
            packet = read_packet(stars, coords)
        except ValueError:
            continue
        for label, fit in fits.items():
            try:
                old = fit(packet.counts)
                if old is None:
                    continue
                values = exterior_at_local_labels(packet, old)
            except ValueError:
                continue
            exterior = {v: values[coords[v][0]] ^ coords[v][1] for v in sites}
            words, costs = zip(*(wire.word(exterior, flip) for flip in (0,1)), strict=True)
            yield VerifiedPair(label, length, None, None, costs, words)


def cocircuit_numbered_file(path, repetitions):
    """Accept a verified zero from the packed calibrated path, then use the ordinary full reader."""
    from struct import iter_unpack
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    wire = PackedNative(path)
    for pair in packed_calibrated_words(wire, {"signed quadruples": cocircuit_fork_word}):
        if not max(pair.costs):
            return pair
    return cocircuit_numbered_pair(iter_unpack("<iii", wire.rows), repetitions)
