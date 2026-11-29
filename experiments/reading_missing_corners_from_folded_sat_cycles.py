"""Read distinct missing-corner products from signed cycle equations and supplied color axes."""

from grouped_tree_selection import insert
from recovering_original_clauses_from_repeated_query_evaluations import read_marked_scopes


def corner_transform(width, vector):
    """Apply the self-inverse binary matrix with one seven-corner factor per position."""
    if not isinstance(width,int) or width < 0:
        raise ValueError("the number of three-site blocks must be a nonnegative integer")
    size = 8**width
    if vector < 0 or vector.bit_length() > size:
        raise ValueError("a coefficient refers to a corner outside the supplied axes")
    packed = vector.to_bytes((size+7)//8,"little")
    table = bytearray((packed[j//8]>>(j%8))&1 for j in range(size))
    stride = 1
    for _ in range(width):
        for start in range(0,size,8*stride):
            for position in range(start,start+stride):
                lane = range(position,position+8*stride,stride)
                total = 0
                for j in lane:
                    total ^= table[j]
                if total:
                    for j in lane:
                        table[j] ^= 1
        stride *= 8
    output = bytearray(len(packed))
    for j,bit in enumerate(table):
        output[j//8] |= bit << (j%8)
    return int.from_bytes(output,"little")


def missing_corners(width, colors, checks, axis_labels):
    """Return the encoded missing tuples seen in the cycle span and its binary rank.

    axis_labels assigns each observed color its base-eight tuple on the recovered
    signed site axes. Correctly recognized closed walks can be supplied in any order.
    Complete marked scopes recover all distinct products, including overlaps.
    """
    if not isinstance(width,int) or width < 0:
        raise ValueError("invalid number of three-site blocks")
    size = 8**width
    labels = [axis_labels[color] for color in colors]
    if len(set(colors)) != len(colors) or len(set(labels)) != len(labels):
        raise ValueError("the color-to-corner map must be one to one")
    if any(z < 0 or z >= size for z in labels):
        raise ValueError("a color is outside the named site axes")
    basis = {}
    for row,rhs in checks:
        if row < 0 or row.bit_length()>len(colors) or rhs != row.bit_count()%2:
            raise ValueError("a signed cycle fails the odd-domain parity check")
        insert(basis,row)
    recovered = 0
    for row in basis.values():
        packed = bytearray((size+7)//8)
        observed = row.to_bytes((len(colors)+7)//8,"little")
        for j,z in enumerate(labels):
            if observed[j//8] & (1 << (j%8)):
                packed[z//8] |= 1 << (z%8)
        recovered |= corner_transform(width,int.from_bytes(packed,"little"))
    output = recovered.to_bytes((size+7)//8,"little")
    return {z for z in range(size) if output[z//8] & (1 << (z%8))}, len(basis)


def read_missing_corners(supports, width, axis_maps):
    """Decode each scope returned by the ordinary signed-bank recognition entry point."""
    for indices, (colors, _, cycles) in read_marked_scopes(supports):
        scope = tuple(indices)
        yield scope, missing_corners(width, colors, cycles, axis_maps[scope])
