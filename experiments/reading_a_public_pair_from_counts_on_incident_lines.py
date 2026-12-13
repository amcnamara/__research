"""The quarter-envelope reader, starting with counts of marked chains by line.

Counts are in AffineDecoder.lines order. The caller constructs the original
SAT print and supplies its public selector blocks and conflicts. No selector,
line values or syndrome representative are arguments to the reader.
"""

from fractions import Fraction as F

from charging_missed_public_chains_to_incident_points import CHAIN_LIMIT, POINT_CUT
from decode_affine_prism_by_all_incident_lines import AffineDecoder
from finding_a_selector_in_centered_point_fibers import centered_list
from majority_on_uniform_reached_regular_syndromes import Evaluation
from verifying_a_public_pair_without_a_supplied_lift import split, verify_pair


def point_set(affine, counts, density=CHAIN_LIMIT, cut=POINT_CUT):
    """Count repeated slots with multiplicity, including the zero direction."""
    q, n = affine.field.q, len(affine.points)
    incident, total = [0]*n, 0
    for positions, count in zip(affine.lines(), counts, strict=True):
        if not isinstance(count, int) or not 0 <= count <= q*q:
            raise ValueError("chain count")
        total += count
        for i in positions:
            incident[i] += count
    if total > density*affine.width:
        return None
    threshold = cut*affine.m*n*q*q
    return bytes(mass > threshold for mass in incident)


def fibers(q, point_bits):
    """Yield (axis from right, fixed prefix, fixed suffix, scalar word)."""
    size = len(point_bits)
    n, stride, axis = q*q, q, 0
    while stride < size:
        groups, rem = divmod(size, stride*n)
        if rem:
            raise ValueError("point set shape")
        for i in range(groups):
            for j in range(stride):
                start = i*n*stride+j
                yield axis, i, j, point_bits[start:start+n*stride:stride]
        stride *= n
        axis += 1
    if stride != size:
        raise ValueError("final axis")


def powers(code, affine, v):
    """Field symbols of v^tensor d before line sampling."""
    wc = code.encoding(v)
    ev = code.evaluate(v)
    for point in affine.points:
        live = all(wc[point[j]*code.q+point[j+1]] for j in range(0, len(point)-1, 2))
        yield ev[point[-1]] if live else 0


def compatible(v, blocks, conflicts):
    return (all(sum(v[j] for j in row) == 1 for row in blocks)
            and all(not (v[i] and v[j]) for i, j in conflicts))


def first_pair(model, decoder, sigma, counts, blocks, conflicts,
               density=CHAIN_LIMIT, cut=POINT_CUT):
    """Test all scalar fibers on one proposal. A successful result is an address."""
    a, code = decoder.affine, decoder.binary.base
    if not isinstance(code, Evaluation) or code.q < 64*code.length:
        raise ValueError("full growing scalar parameters required")
    points = point_set(a, counts, density, cut)
    if points is None:
        return None
    blocks = tuple(map(tuple, blocks))
    conflicts = tuple(conflicts)
    for _, _, _, bits in fibers(code.q, points):
        for v in centered_list(code, bits):
            if not compatible(v, blocks, conflicts):
                continue
            encoded = decoder.encode(tuple(powers(code, a, v)))
            word = split(model, {j for j, b in enumerate(encoded) if b})
            s = bytearray(word[x] ^ word[y] ^ word[z] for x, y, z in model.rows())
            if verify_pair(model, decoder, sigma, s)[0]:
                return s
    return None


def control():
    # A shorter one-slot analog of the point stage. The increasing family
    # uses 649 slots and the actual scalar interpolation threshold.
    q = 4
    a = AffineDecoder.printed(q, 2, 2, 1)
    code = Evaluation(q, a.field.modulus, 2)
    for v in ((0, 1), (1, 1)):
        table = tuple(powers(code, a, v))
        support = {i for i, x in enumerate(table) if x}
        assert len(support) == 18
        counts = [q*(q-1)*int(line[0] in support) for line in a.lines()]
        assert F(sum(counts), a.width) == F(27,128)
        obs = point_set(a, counts)
        assert obs == bytes(bool(t) for t in table)
        rows = list(fibers(q, obs))
        assert len(rows) == q
        assert sum(tuple(bits) == code.encoding(v) for _, _, _, bits in rows) == 3
        assert point_set(a, [q*q]*len(counts)) is None
    # Test both strides and every index of a higher-order view directly.
    values = bytes(range(128))
    visited = 0
    for axis, i, j, row in fibers(2, values):
        stride = 2*4**axis
        assert list(row) == [(4*i+k)*stride+j for k in range(4)]
        visited += len(row)
    assert visited == 3*len(values)
    print("full one-slot point tables", 2, "scalar slices", 2*q, "higher-axis entries", visited)


if __name__ == "__main__":
    control()
