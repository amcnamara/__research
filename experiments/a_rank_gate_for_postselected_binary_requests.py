"""An output screen stable against small binary hash changes.

The full-row Gram test is used even at matrices of deficient rank.
The filter needs the public partition, the equations and a candidate only.
"""
from listing_one_hot_survivors_at_a_fixed_binary_width import parity, works


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def directions(blocks):
    """Differences of vertices 1 and 2 from vertex 0 in each triple."""
    return tuple((1 << triple[0]) ^ (1 << v)
                 for triple in blocks for v in triple[1:])


def projected(rows, blocks):
    """Eliminate both the signed offset and the common column in each block."""
    dirs = directions(blocks)
    return tuple(sum(parity((row >> 1) & v) << j for j,v in enumerate(dirs))
                 for row in rows)


def third(x, blocks, flip):
    """In each triple return the difference between the two unused vertices."""
    y = x ^ flip
    h = 0
    for j,block in enumerate(blocks):
        vertex, = [a for a,i in enumerate(block) if y >> i & 1]
        h |= (3,2,1)[vertex] << (2*j)
    return h


def dual(v, h, k):
    """Blockwise product (J+h_i h_i^T) v over the binary field."""
    lo = ((1 << (2*k))-1)//3
    switched = ((v & lo) << 1) ^ ((v >> 1) & lo)
    a = v & h
    b = (a ^ (a >> 1)) & lo
    return switched ^ ((3*b) & h)


def corank(A, h, k):
    gram = []
    for row in A:
        u = dual(row,h,k)
        gram.append(sum(parity(u & v) << j for j,v in enumerate(A)))
    return len(A)-rank(gram)


def suppress(rows, blocks, flip, candidate, threshold):
    if candidate is None or not works(rows,candidate):
        return None
    if corank(projected(rows,blocks),third(candidate,blocks,flip),len(blocks)) >= threshold:
        return None
    return candidate
