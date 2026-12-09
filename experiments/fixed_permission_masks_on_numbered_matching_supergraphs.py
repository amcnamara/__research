"""Fixed masks for the original numbered alternate-pivot matching file."""

from copy import copy

from check_matching_duality_on_two_cliques_and_isolates import clique_projection


def permutation_edges(pi):
    side = len(pi)
    return sum(1 << (side*i + j) for i, j in enumerate(pi))


def triangular_missing(pi):
    side = len(pi)
    return sum(1 << (side*i + pi[j]) for i in range(side) for j in range(i, side))


def masked_file(host, base, side, keep):
    """Prepend the two switch deletions on every off-mask cross cell.

    After the prologue all inputs agreeing on the retained cells have the
    same active clause database. The rest of the proof is the frozen file.
    Every copy of the seven-row pads stays in the original numbered input.
    """
    if keep < 0 or keep.bit_length() > side*side:
        raise ValueError("mask outside the cross matrix")
    size = 2*side+2
    actual, labels = clique_projection(size, side+1)
    if actual != side or len(labels) != len(host.permissions):
        raise ValueError("the mask and public numbered host have different sides")
    enabled = list(host.printed_permissions((1,)*len(labels)))
    denied = list(host.printed_permissions((0,)*len(labels)))
    deletions = []
    for i, site in enumerate(labels):
        if site >= 0 and not keep & (1 << site):
            deletions.extend(((True, enabled[8*i+7]), (True, denied[8*i+7])))
    assert len(deletions) == 2*(side*side - keep.bit_count())
    file = copy(base)
    file.ops = deletions + base.ops
    return file, tuple(row for _, row in deletions)


def row_bit_deletions(side):
    """A uniform menu primitive can delete one side of one row's column-bit split."""
    bits = (side-1).bit_length()
    return {(i, b, v): sum(1 << (side*i+j) for j in range(side) if ((j >> b) & 1) == v)
            for i in range(side) for b in range(bits) for v in range(2)}


def mask_for_extras(pi, missing, pieces):
    """Exhibit a member of the fixed menu when a contained matching is given."""
    side = len(pi)
    chosen = permutation_edges(pi)
    if missing & chosen != chosen:
        raise ValueError("the matching must be present among the missing cells")
    extra = missing ^ chosen
    used = []
    while extra:
        lowest = extra & -extra
        i, j = divmod(lowest.bit_length()-1, side)
        bit = (j ^ pi[i]).bit_length()-1
        used.append((i, bit, (j >> bit) & 1))
        extra &= ~pieces[used[-1]]
    keep = (1 << (side*side))-1
    for key in used:
        keep &= ~pieces[key]
    assert keep & missing == chosen
    return keep, tuple(used)
