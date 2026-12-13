"""A hidden polynomial modulus at the ordered syndrome entrance.

The labels may be permuted before encoding. The printer still uses the
prescribed ordering of the outer triples, source copies, pads and marker.
"""
from itertools import product

from check_all_numbered_layouts_for_the_moving_charge import rotate
from four_changed_labels_in_two_binary_field_charts import primes
from global_moment_test_for_a_prescribed_cubic_syndrome import extend_binary
from named_direction_check_on_the_prescribed_matrix import dimensions
from read_one_integer_from_numbered_syndrome_rows import (
    affine, code, indices, inverse, moduli, remainder, repeated, xor)
from reading_both_charges_from_normalized_diagonals_alone import received


def square(x):
    return sum(1 << (2*i) for i in indices(x))


def diagonal_locations(q, copies, start):
    """Only unit masks at each evaluation, in evaluation-major order."""
    leaders = {}
    rank = 0
    for h in range(1,q):
        orbit = (h,rotate(h),rotate(rotate(h)))
        if h == min(orbit):
            for j,u in enumerate(orbit):
                if u & (u-1) == 0:
                    leaders[u] = rank,j
            rank += 1
    for z in range(q):
        for i in range(q.bit_length()-1):
            mask = 1 << i
            r,j = leaders[mask]
            t = z*q + mask
            block = (r*q+z)*q**4 + t*q**2 + t
            yield start + 3*copies*block + j


def diagonal(forms, spec):
    q,copies,_ = spec
    for first in diagonal_locations(*spec):
        old = forms[first] >> 1
        ones = 0
        for i in range(first,first+3*copies,3):
            if forms[i]>>1 != old:
                raise ValueError("repetitions disagree on linear parts")
            ones += forms[i]&1
        yield (old<<1) | int(ones*2 > copies)


def square_witness(rows, m):
    """rows[z*m+i] is the affine form for bit i of the field value at z."""
    assert m%2 == 0
    for z in range(1<<(m//2)):
        a,b = z*m,square(z)*m
        for i in range(m//2,m):
            if rows[a+i]:
                j = next(indices(rows[a+i]))
                def column(k):
                    return sum(((rows[k+h]>>j)&1)<<h for h in range(m))
                w,u = column(a),column(b)
                return z,j,square(w)^u
    return None


def unit_rows(q, f, length):
    for x in range(q):
        cols = [0]*(q.bit_length()-1)
        power = 1
        for i in range(length):
            for j in indices(power):
                cols[j] |= 1<<i
            power = remainder(xor(x<<j for j in indices(power)),f)
        yield from cols


def recover(rows, q, f, length):
    enc = list(unit_rows(q,f,length))
    back = inverse(enc,length)
    out = [xor(rows[i] for i in indices(v)) for v in back]
    if any(r != xor(out[i] for i in indices(v))
           for v,r in zip(enc,rows,strict=True)):
        return None
    return out


def scalar_candidates(rows, q, length):
    w = square_witness(rows,q.bit_length()-1)
    for f in moduli(q):
        if w is not None and remainder(w[-1],f):
            continue
        result = recover(rows,q,f,length)
        if result is not None:
            yield f,result
        if w is not None:
            return


def bounded_exception(q,paired=False):
    m = q.bit_length()-1
    d = 2*(len(list(primes(q-1)))+(m-1).bit_length())
    if paired:
        return m <= 6*15000**2*d+30
    return m <= 96*d+26


def literal_cube_trial(flat, marker, q, choices):
    """Rare finite alternative, exponential in the label count.

    Enumerate only coefficient vectors for ONE accepted scalar code.
    Test against the actual affine space, including every dense entry.
    """
    ix = range(q*q)
    bits = set()
    for word in choices:
        def equations():
            for i,j,k in product(ix,repeat=3):
                yield flat[(i*q*q+j)*q*q+k] ^ (word[i]&word[j]&word[k])
        for b in (0,1):
            if b not in bits and extend_binary({},
                    (x for group in ((marker^b,),equations()) for x in group)):
                bits.add(b)
        if len(bits)==2:
            break
    return tuple(sorted(bits))


def read_numbered(rows, rhs, marker, budget, stats, *, paired=False):
    """Promise entrance. Return all extendible values of the marked bit.

    Uses a finite cube test only on ambiguous small proposals.
    No one supplies an order of interior labels or a conflict graph.
    """
    spec = dimensions(rows,marker,len(rhs))
    if spec is None or budget*8 != len(rhs) or spec[0] < 64:
        return None
    q,_,_ = spec
    a = affine(rows,rhs)
    if a is None:
        return None
    enc = list(diagonal(a,spec))
    width = q//64
    stats["witness"] = square_witness(enc,q.bit_length()-1)
    choices = []
    reports = {}
    if paired:
        from paired_token_banks_from_the_normalized_diagonal_alone import paired_received
    for f, forms in scalar_candidates(enc,q,width):
        choices.append(f)
        try:
            if paired:
                report = paired_received(forms,a[marker])
            else:
                report = received(forms,a[marker])
        except (AssertionError,ValueError,KeyError):
            continue
        reports[f] = report
    stats["charts"] = choices
    stats["reports"] = reports
    allowed = {tuple(b for b in range(2) if r[-1][b][2])
               for r in reports.values()}
    if len(allowed)==1:
        return allowed.pop()
    if not reports or not bounded_exception(q,paired):
        return None
    stats["bounded_fallback"] = True
    flat = repeated(a,*spec)
    if flat is None:
        return None
    # No product conflicts are used, even on the bounded exceptions.
    # A true encoded diagonal is in EVERY accepted scalar image.
    basis = list(code(q,choices[0],width))
    words = ([((s&v).bit_count()&1) for v in basis] for s in range(1<<width))
    return literal_cube_trial(flat,a[marker],q,words)
