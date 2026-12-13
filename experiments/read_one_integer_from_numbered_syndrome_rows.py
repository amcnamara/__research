"""Reference entrance from the written M, syndrome, mark and budget.

The very large field layouts here are the literal polynomial algorithm.
Use the 64-cell optimization for the printed small regression. A separate
test exercises the field transform, its inverse and the coefficient checks.
"""
from itertools import product

import numpy as np

from check_prescribed_cubic_moments_from_written_matrix_rows import extract
from global_moment_test_for_a_prescribed_cubic_syndrome import extend_binary
from regular_three_check_amplification_of_binary_tensor_triples import field_triples
from shared_integer_from_numbered_cubic_tables import read_projection


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def xor(values):
    z = 0
    for v in values:
        z ^= v
    return z


def affine(rows, rhs):
    """Every coordinate as an affine bit in the same free coordinates."""
    basis = {}
    if not extend_binary(basis, (xor(1 << (int(j)+1) for j in row) ^ value
                                 for row, value in zip(rows, rhs, strict=True))):
        return None
    normal = [1]
    count = max(len(rhs), 1+max(int(j) for row in rows for j in row))
    for i in range(1, count+1):
        if i+1 in basis:
            normal.append(xor(normal[j] for j in indices(basis[i+1] ^ (1 << i))))
        else:
            normal.append(1 << i)
    return normal[1:]


def remainder(a, f):
    while a.bit_length() >= f.bit_length():
        a ^= f << (a.bit_length()-f.bit_length())
    return a


def moduli(q):
    degree = q.bit_length()-1
    for f in range(q+1, 2*q, 2):
        if all(remainder(f, g) for g in range(3, 1 << (1+degree//2), 2)):
            yield f


def code(q, f, length):
    """Evaluation point, then form, both in increasing coefficient order."""
    for z in range(q):
        powers = [1]
        for _ in range(1, length):
            powers.append(remainder(xor(z << i for i in indices(powers[-1])), f))
        for h in range(q):
            yield sum(((a & h).bit_count() % 2) << j for j, a in enumerate(powers))


def inverse(rows, length):
    basis = {}
    for j, v in enumerate(rows):
        u = 1 << j
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i] = v, u
                break
            b, c = basis[i]
            v, u = v ^ b, u ^ c
        if len(basis) == length:
            break
    if len(basis) != length:
        raise ValueError('singular scalar encoder')
    result = []
    for i in range(length):
        v, u = basis[i]
        result.append(u ^ xor(result[j] for j in indices(v ^ (1 << i))))
    return result


def transform(flat, old, rows):
    supports = [tuple(indices(v)) for v in rows]
    for a, b, c in product(supports, repeat=3):
        yield xor(flat[(i*old+j)*old+k] for i, j, k in product(a, b, c))


def recover_tensor(flat, encoder, length):
    n = len(encoder)
    back = inverse(encoder, length)
    values = list(transform(flat, n, back))
    tensor = dict(zip(product(range(length), repeat=3), values, strict=True))
    if any(v != tensor[tuple(sorted(s))] for s, v in tensor.items()):
        return None
    if any(v != z for v, z in zip(transform(values, length, encoder), flat, strict=True)):
        return None
    return tensor


def candidates(size):
    q = 64
    while 2*q**6 <= size:
        b = q**6
        for copies in range(max(2, (16*size+17*b-1)//(17*b)), size//b+1):
            d, rem = divmod(size-copies*b, 8)
            if rem == 0 and 128*d <= copies*b:
                yield q, copies, d
        q *= 4


def repeated(forms, q, copies, start):
    """Obtain majority affine forms before trying a coefficient basis."""
    flat = [0]*(q**6)
    bill = 0
    for j, orbit in enumerate(field_triples(q)):
        for port, cell in enumerate(orbit):
            i = start + 3*copies*j + port
            x = forms[i] >> 1
            ones = 0
            for off in range(i, i+3*copies, 3):
                if forms[off] >> 1 != x:
                    return None
                ones += forms[off] & 1
            bill += min(ones, copies-ones)
            if 32*bill > copies*len(flat):
                return None
            flat[cell] = (x << 1) | int(2*ones > copies)
    return flat


def layouts(m, s, p, t):
    """Only the public numbered data. Rows list three distinct column IDs."""
    rows = np.asarray(m)
    n = len(s)
    if (n < 8 or n != 8*t or not 0 <= p < n or rows.shape != (n, 3)
            or not np.issubdtype(rows.dtype, np.integer)
            or rows.min() < 0 or rows.max() >= n or any(v not in (0, 1) for v in s)):
        return
    cols = np.asarray(rows, dtype=np.int64)
    if (any(np.any(cols[:, a] == cols[:, b]) for a, b in ((0, 1), (1, 2), (0, 2)))
            or not np.all(np.bincount(cols.ravel(), minlength=n) == 3)):
        return
    rhs = bytes(map(int, s))
    mini = extract(cols, rhs, p, {})
    if mini is not None:
        yield ('miniature',), mini
    forms = None
    for q, copies, d in candidates(n):
        if forms is None:
            forms = affine(cols, rhs)
            if forms is None:
                return
        flat = repeated(forms, q, copies, d)
        if flat is None:
            continue
        for f in moduli(q):
            for length in range(q//256+1, q//64+1):
                encoder = list(code(q, f, length))
                tensor = recover_tensor(flat, encoder, length)
                if tensor is not None:
                    yield (q, copies, d, f, length), (tensor, forms[p])


def read(m, s, p, t, stats):
    """Decline if no checked layout determines a unique survivor."""
    for layout, data in layouts(m, s, p, t):
        log = stats[layout] = {}
        verdict = read_projection(*data, log)
        if verdict is not None:
            return verdict
    return None
