"""Find a dense column flat in a received binary parity observation matrix."""

from fractions import Fraction

from binary_column_base_packing import LinearBasis, pack_copies


def dense_flat_at_threshold(columns, rank, copies):
    """Return a maximizer of |S| - copies * rank(S) using matroid union."""
    if type(copies) is not int or copies <= 0 or type(rank) is not int or rank < 0:
        raise ValueError("the threshold must be a positive integer and the rank nonnegative")
    span = LinearBasis()
    names = list(columns)
    for index, site in enumerate(names):
        value = columns[site]
        if type(site) is not int or site < 0 or type(value) is not int or not 0 < value < 1 << rank:
            raise ValueError("expected nonzero binary columns indexed by nonnegative integers")
        span.insert(value, index)
    if len(span.pivots) != rank:
        raise ValueError("the supplied columns must have full row rank")
    if not columns or copies > len(columns):
        return frozenset()
    # The exchange algorithm stores column identifiers as positions in a bitset.
    # Compact the labels before sending it a matrix with sparse external names.
    indexed = {index: columns[site] for index, site in enumerate(names)}
    bases, obstruction = pack_copies(indexed, rank, copies)
    if bases is not None:
        return frozenset(columns)
    return frozenset(names[index] for index in obstruction)


def discover_dense_flat(columns, rank, eta, exponent=2):
    """Split at the least T with eta**T <= (rank+1)**(-exponent)."""
    eta = Fraction(eta)
    if not 0 <= eta < 1 or type(exponent) is not int or exponent <= 0:
        raise ValueError("expected a parity bound in [0,1) and a positive integer exponent")
    budget = (rank+1)**exponent
    lo, hi = 0, 1
    # No positive-rank restriction can pack more bases than there are columns.
    # This cap also keeps a near-one rational eta from causing a large loop.
    limit = len(columns)+1
    while hi < limit and budget * eta**hi > 1:
        lo, hi = hi, min(2*hi, limit)
    while hi-lo > 1:
        middle = (lo+hi)//2
        if budget * eta**middle <= 1:
            hi = middle
        else:
            lo = middle
    return dense_flat_at_threshold(columns, rank, hi)
