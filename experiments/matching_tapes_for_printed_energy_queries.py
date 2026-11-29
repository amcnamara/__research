"""Construct and verify couplings on readable physical helper signs."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from affine_orbit_tests_for_native_pair_merges import apply_columns, coordinate_solver, echelon, insert, solutions
from intersecting_physical_queries_on_sat_restrictions import PhysicalCycleEncoder, cycle_clauses, printed_restriction


def _fiber(columns, target):
    width = max((target, *columns)).bit_length()
    equations = []
    for i in range(width):
        row = sum(((col >> i) & 1) << (j + 1) for j, col in enumerate(columns))
        equations.append(row | ((target >> i) & 1))
    return solutions(equations, len(columns))


@dataclass(frozen=True)
class AffineTapeCoupling:
    starts: tuple
    directions: tuple
    common_rank: int
    mismatch_bits: int | None

    @property
    def agreement(self):
        if self.mismatch_bits is None:
            return Fraction(0)
        return Fraction(1, 1 << self.mismatch_bits)

    @property
    def fair_bits(self):
        return max(map(len, self.directions))

    def tapes(self, seed, *, matched=False):
        """Unconditional marginals are uniform; matched=True samples their equality conditioning."""
        if not 0 <= seed < 1 << self.fair_bits:
            raise ValueError("joint tape outside its range")
        if matched:
            if self.mismatch_bits is None:
                raise ValueError("disjoint affine images")
            seed &= ~(((1 << self.mismatch_bits) - 1) << self.common_rank)
        return tuple(start ^ apply_columns(dirs, seed & ((1 << len(dirs)) - 1))
                     for start, dirs in zip(self.starts, self.directions))


def affine_coupling(left, a, right, b):
    """Columns and offsets describe two affine functions on uniformly random binary tapes."""
    left, right = tuple(left), tuple(right)
    if any(type(col) is not int or col < 0 for col in (a, b, *left, *right)):
        raise ValueError("affine masks must be nonnegative integers")
    masks = ((1 << len(left)) - 1, (1 << len(right)) - 1)
    fiber = _fiber(left + right, a ^ b)
    if not fiber:
        dirs = tuple(tuple(1 << j for j in range(len(cols))) for cols in (left, right))
        return AffineTapeCoupling((0, 0), dirs, 0, None)

    origin = fiber[0]
    starts = (origin & masks[0], origin >> len(left))
    common, first, second = {}, [], []
    for point in fiber[1:]:
        direction = point ^ origin
        x, y = direction & masks[0], direction >> len(left)
        if insert(common, apply_columns(left, x)):
            first.append(x)
            second.append(y)

    ranks = []
    directions = []
    for cols, shared in ((left, first), (right, second)):
        public_basis = dict(common)
        tape_dirs = list(shared)
        for j, col in enumerate(cols):
            if insert(public_basis, col):
                tape_dirs.append(1 << j)
        ranks.append(len(public_basis))
        tape_dirs.extend(_fiber(cols, 0)[1:])
        if len(tape_dirs) != len(cols):
            raise AssertionError("tape basis dimension mismatch")
        directions.append(tuple(tape_dirs))
    size = len(common)
    return AffineTapeCoupling(starts, tuple(directions), size, max(ranks) - size)


def _proper(row, variables):
    return len(row) == 3 and len({abs(v) for v in row}) == 3 and all(1 <= abs(v) <= variables for v in row)


def clause_payload(clauses, variables):
    """Fixed-width signed variable names for the metadata slots of an old cycle."""
    if variables < 1:
        raise ValueError("a positive variable count is required")
    width = 1 + (variables - 1).bit_length()
    bits = []
    for row in clauses:
        if not _proper(row, variables):
            raise ValueError("expected a proper ternary clause")
        for v in row:
            value = 2 * (abs(v) - 1) + int(v < 0)
            bits.extend((value >> j) & 1 for j in range(width))
    return tuple(bits)


def read_clauses(bits, variables):
    if variables < 1:
        raise ValueError("a positive variable count is required")
    width = 1 + (variables - 1).bit_length()
    if len(bits) % (3 * width) or any(v not in (0, 1) for v in bits):
        raise ValueError("malformed signed clause data")
    names = []
    for i in range(0, len(bits), width):
        value = sum(b << j for j, b in enumerate(bits[i:i + width]))
        names.append((1 + value // 2) * (-1 if value & 1 else 1))
    rows = tuple(tuple(names[i:i + 3]) for i in range(0, len(names), 3))
    if any(not _proper(row, variables) for row in rows):
        raise ValueError("decoded clause outside the proper inventory")
    return rows


def clause_residuals(clauses, variables, tape):
    """Two quadratic equations per proper clause, with one private auxiliary per clause."""
    if not 0 <= tape < 1 << (variables + len(clauses)):
        raise ValueError("private assignment has the wrong size")
    residual = 0
    for j, row in enumerate(clauses):
        if not _proper(row, variables):
            raise ValueError("expected a proper ternary clause")
        a, b, c = (((tape >> (abs(v) - 1)) & 1) ^ int(v > 0) for v in row)
        aux = (tape >> (variables + j)) & 1
        residual |= ((aux ^ (a & b)) | ((aux & c) << 1)) << (2 * j)
    return residual


def pack_cycle(signs, length, payload):
    """Duplicate original signed cycle clauses to store a public binary input."""
    rows = cycle_clauses(signs, length)
    payload = tuple(payload)
    if any(bit not in (0, 1) for bit in payload):
        raise ValueError("the payload must be binary")
    return rows + tuple(rows[bit] for bit in payload)


def read_cycle(rows, length, tag_width, decorated):
    """Return the old verifier and metadata read from the actual signed rows."""
    if length < 3 or len(rows) < 4 * length or any(len(row) != 3 for row in rows):
        raise ValueError("incomplete signed cycle")
    signs = sum(int(rows[4 * i][1] < 0) << i for i in range(length))
    initial = cycle_clauses(signs, length)
    if tuple(rows[:4 * length]) != initial:
        raise ValueError("invalid cycle header")
    markers = {initial[0]: 0, initial[1]: 1}
    if any(row not in markers for row in rows[4 * length:]):
        raise ValueError("unrecognized metadata clause")
    data = tuple(markers[row] for row in rows[4 * length:])
    cycle = PhysicalCycleEncoder(signs, length, tag_width, decorated)
    cycle.clauses = tuple(rows)
    return cycle, data


def read_restriction(rows, length, tag_width, decorated):
    """Recover the original word and prefix from its fixed-size proper pin padding."""
    variables = length + 1
    if len(rows) < 4 * variables:
        raise ValueError("missing restriction rows")
    body, tail = rows[:-4 * variables], rows[-4 * variables:]
    if any(len(row) != 3 for row in tail):
        raise ValueError("malformed restriction row")
    prefix = []
    for i in range(variables):
        group = tail[4 * i:4 * i + 4]
        if len({row[0] for row in group}) != 1:
            break
        prefix.append(int(group[0][0] > 0))
    if tuple(rows) != printed_restriction(body, variables, prefix):
        raise ValueError("invalid fixed-size restriction")
    cycle, data = read_cycle(body, length, tag_width, decorated)
    return cycle, data, tuple(prefix)


def emit_tag(cycle, prefix, u, v, tag):
    if not 0 <= tag < 1 << cycle.extra_bits:
        raise ValueError("tag exceeds its designated helper field")
    return cycle.emit_switches(prefix, u, v, tag)


def _indices(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def outer(left, right, right_width):
    return sum(right << (i * right_width) for i in _indices(left))


def guarded_tag(tag, frames, side):
    """Separate the two roles on singular tapes and retain all full-rank agreements."""
    if side not in (0, 1) or tag < 0:
        raise ValueError("invalid role or tag")
    singular = any(len(echelon(frame)) != len(frame) for frame in frames)
    return (tag << 2) | ((1 + side) if singular else 0)


def transport_tensor_frames(frames, change):
    """Apply a supplied invertible change to the right of every rectangular frame."""
    if len(frames) != 3 or len(change) != 3:
        raise ValueError("three frame changes are required")
    result = []
    for frame, cols in zip(frames, change):
        if (len(cols) != len(frame) or any(not 0 <= col < 1 << len(frame) for col in cols)
                or len(echelon(cols)) != len(frame)):
            raise ValueError("invalid change of basis")
        result.append(tuple(apply_columns(frame, v) for v in cols))
    return tuple(result)


def graph_tag(graph, columns, width):
    """Pack the cubic vertex moment and transformed binary adjacency matrix."""
    if not columns or any(not 0 <= col < (1 << width) for col in columns):
        raise ValueError("invalid rectangular vertex frame")
    if not 0 <= graph < 1 << (len(columns) * (len(columns) - 1) // 2):
        raise ValueError("invalid graph bit vector")
    cubic = 0
    for col in columns:
        cubic ^= outer(col, outer(col, col, width), width * width)
    adjacency = 0
    for k, (a, b) in enumerate(combinations(columns, 2)):
        if graph & (1 << k):
            adjacency ^= outer(a, b, width) ^ outer(b, a, width)
    return adjacency | (cubic << (width * width))


def recover_graph_map(g, h, first, second, width):
    if len(first) != len(second) or len(echelon(first)) != len(first):
        raise ValueError("one full-rank left frame is required")
    if graph_tag(g, first, width) != graph_tag(h, second, width):
        raise ValueError("different physical tags")
    where = {v: j for j, v in enumerate(second)}
    permutation = tuple(where[v] for v in first)
    edges = list(combinations(range(len(first)), 2))
    edge_number = {edge: i for i, edge in enumerate(edges)}
    renamed = sum(((g >> i) & 1) << edge_number[tuple(sorted((permutation[u], permutation[v])))]
                  for i, (u, v) in enumerate(edges))
    if renamed != h:
        raise ValueError("the recovered map is not an isomorphism")
    return permutation


def tensor_entries(tensor, shape):
    if len(shape) != 3 or min(shape) < 1 or not 0 <= tensor < 1 << (shape[0] * shape[1] * shape[2]):
        raise ValueError("invalid binary tensor dimensions")
    for address in _indices(tensor):
        ij, k = divmod(address, shape[2])
        i, j = divmod(ij, shape[1])
        yield i, j, k


def mode_ranks(tensor, shape):
    slices = [[0] * n for n in shape]
    for i, j, k in tensor_entries(tensor, shape):
        slices[0][i] |= 1 << (j * shape[2] + k)
        slices[1][j] |= 1 << (i * shape[2] + k)
        slices[2][k] |= 1 << (i * shape[1] + j)
    return tuple(len(echelon(mode)) for mode in slices)


def tensor_tag(tensor, frames, widths):
    if len(frames) != 3 or len(widths) != 3 or min(widths) < 1:
        raise ValueError("expected three positive output dimensions")
    shape = tuple(map(len, frames))
    if any(any(not 0 <= col < 1 << size for col in frame) for frame, size in zip(frames, widths)):
        raise ValueError("column exceeds its output width")
    tag = 0
    for i, j, k in tensor_entries(tensor, shape):
        last = outer(frames[1][j], frames[2][k], widths[2])
        tag ^= outer(frames[0][i], last, widths[1] * widths[2])
    return tag


def recover_tensor_change(left, right, first, second, widths):
    """Return invertible maps taking right to left from an informative equal output."""
    shape = tuple(map(len, first))
    if shape != tuple(map(len, second)) or mode_ranks(left, shape) != shape:
        raise ValueError("equal dimensions and a concise left tensor are required")
    if any(len(echelon(frame)) != size for frame, size in zip(first, shape)):
        raise ValueError("singular left frame")
    if tensor_tag(left, first, widths) != tensor_tag(right, second, widths):
        raise ValueError("different physical tags")
    change = []
    for source, target, size in zip(first, second, shape):
        coordinates = coordinate_solver(source)
        cols = tuple(coordinates(v) for v in target)
        if len(echelon(cols)) != size or any(apply_columns(source, col) != v for col, v in zip(cols, target)):
            raise ValueError("the recovered frame change is invalid")
        change.append(cols)
    if tensor_tag(right, change, shape) != left:
        raise ValueError("the returned matrices do not carry the given tensors")
    return tuple(change)
