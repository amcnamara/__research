"""Directed bounds for the optimal complete query cost on finite products of raw faces."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, isqrt, prod

from microscopic_output_from_signed_row_queries import native_packet, private_fields


@cache
def return_numerator(sizes, counts, cap):
    """The return probability times 8**sum(counts), using integer coefficients."""
    if cap < 0:
        return 0
    n = sum(counts)
    if cap >= n:
        return 8**n
    index = next(i for i, count in enumerate(counts) if count)
    rest = list(counts)
    rest[index] -= 1
    rest = tuple(rest)
    k = sizes[index]
    return (k * return_numerator(sizes, rest, cap)
            + (8-k) * return_numerator(sizes, rest, cap-1))


def inverse_sqrt_bracket(numerator, denominator, bits):
    scale = 1 << bits
    low = isqrt((denominator * scale**2) // numerator)
    exact = low**2 * numerator == denominator * scale**2
    return Fraction(low, scale), Fraction(low + int(not exact), scale)


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for first in range(n+1):
        for tail in compositions(n-first, parts-1):
            yield (first, *tail)


def face_bounds(masses, rows, cap, bits=128):
    """masses[k] is the one-row target mass on all size-k uniform faces.

    The mass outside the faces can be arbitrary. A one-atom capped proposal
    covers this residual at cost bounded only by the row count and query cap.
    Returns lower and upper bounds for the full optimal reverse moment.
    """
    if rows < 1 or not 0 <= cap <= rows or bits < 1:
        raise ValueError("invalid row count, cap or precision")
    if not masses or min(masses.values()) < 0 or sum(masses.values()) > 1:
        raise ValueError("the specified masses must form a subprobability")
    if any(k not in range(1,9) for k in masses):
        raise ValueError("every face must have one through eight raw values")
    sizes = tuple(sorted(k for k, mass in masses.items() if mass))
    if not sizes:
        raise ValueError("supply a positive face mass")
    low = high = Fraction(0)
    scale = 8**rows
    for counts in compositions(rows, len(sizes)):
        remaining = rows
        multiplicity = 1
        for count in counts:
            multiplicity *= comb(remaining, count)
            remaining -= count
        weight = multiplicity * prod(masses[k]**count for k, count in zip(sizes, counts))
        numerator = return_numerator(sizes, counts, cap)
        left, right = inverse_sqrt_bracket(numerator, scale, bits)
        low += weight * left
        high += weight * right
    point = return_numerator((1,), (rows,), cap)
    _, residual_rate = inverse_sqrt_bracket(point, scale, bits)
    high += (1-sum(masses.values())**rows) * residual_rate
    return low**2, high**2


def native_tables(decorated):
    packet = native_packet(decorated)
    warm, cold, private = Counter(), Counter(), Counter()
    maximum = max(max(row) for row in packet.weights)
    for z, row in enumerate(packet.weights):
        fields = private_fields(z, decorated)
        face = [y for y in range(8) if all(not d or y >> i & 1 for i, d in enumerate(fields))]
        assert all(row[y] == row[7] for y in face)
        warm[len(face)] += len(face) * row[7]
        private[len(face)] += sum(row)
        if row[7] == maximum:
            assert sum(w == maximum for w in row) == len(face)
            cold[len(face)] += len(face)
    return ({k: Fraction(w, packet.total) for k,w in warm.items()},
            {k: Fraction(w, sum(cold.values())) for k,w in cold.items()}, dict(cold),
            {k: Fraction(w, packet.total) for k,w in private.items()})


def exact_small_faces():
    """Project literal indicator vectors and compare the return on each face atom."""
    from raw_bit_degree_for_independent_or_clauses import walsh_transform
    checks = 0
    for factors in (((0,3,6),), ((1,2), (0,3,6)), ((3,), (1,7), (0,2,5,6))):
        n = len(factors)
        words = tuple(product(range(8), repeat=n))
        inside = [all(y in face for face,y in zip(factors,word)) for word in words]
        mask_counts = [sum(bool(m) for m in word) for word in words]
        spectrum = walsh_transform(list(map(int,inside)))
        face_count = Counter(map(len, factors))
        sizes = tuple(sorted(face_count))
        counts = tuple(face_count[k] for k in sizes)
        for cap in range(n+1):
            truncated = [amp if j <= cap else 0 for j,amp in zip(mask_counts,spectrum)]
            projected = walsh_transform(truncated)
            exact = return_numerator(sizes, counts, cap)
            assert all(x == exact for x, hit in zip(projected,inside) if hit)
            assert sum(a*a for a in truncated) == sum(inside) * exact
            checks += sum(inside)
    return checks


def translated_face_controls():
    """Check all conditional outputs of two projected translated faces on two rows."""
    from raw_bit_degree_for_independent_or_clauses import walsh_transform
    fields = ((1,0,0), (0,2,1))
    odds = Fraction(1,4)
    words = tuple(product(range(8), repeat=2))
    counts = [sum(bool(m) for m in word) for word in words]
    eligible = []
    for field in fields:
        forced = sum(1 << i for i, d in enumerate(field) if d)
        orientations = []
        for v in range(8):
            if v & ~forced:
                continue
            probability = prod((1 if v >> i & 1 else odds**d)/(1+odds**d)
                               for i,d in enumerate(field) if d)
            orientations.append((v, forced, probability))
        eligible.append(orientations)
    checks = 0
    for cap in range(3):
        target = [Fraction(0) for _ in words]
        proposal = [Fraction(0) for _ in words]
        hit = Fraction(return_numerator((4,2),(1,1),cap),64)
        for choice in product(*eligible):
            weight = prod(p for _,_,p in choice)
            inside = [all(y & mask == v for y,(v,mask,_) in zip(word,choice)) for word in words]
            spec = walsh_transform(list(map(int,inside)))
            amp = walsh_transform([v if j<=cap else 0 for v,j in zip(spec,counts)])
            norm = sum(v*v for v in amp)
            for i,v in enumerate(amp):
                target[i] += weight * inside[i]/sum(inside)
                proposal[i] += weight * v*v/norm
        assert sum(target) == sum(proposal) == 1
        for want,got in zip(target,proposal):
            assert got >= hit*want > 0
            checks += 1
    return checks


if __name__ == "__main__":
    print("Exact projected face atoms and translated thermal comparisons",
          exact_small_faces(), translated_face_controls())
    for decorated, floor in ((False,153404999825689160536), (True,161979633765869272695)):
        warm, cold, ground, private = native_tables(decorated)
        assert sum(private.values()) == 1 and 0 < private[8] < Fraction(2**16, 2**256)
        lower, upper = face_bounds(warm, 2, 1, bits=320)
        assert Fraction(floor,10**20) < lower <= upper < Fraction(floor+1,10**20)
        assert upper-lower < Fraction(2,10**75)
        kappa = sum(w*(1-Fraction(k,8)) for k,w in cold.items())
        assert kappa == (Fraction(781,1304) if decorated else Fraction(697,1208))
        cap_controls = []
        for n in (2, 8, 16, 32, 64):
            cap = int(kappa*n)
            low, high = face_bounds(cold, n, cap)
            assert 1 <= low <= high < 16 and high-low < Fraction(1,10**30)
            cap_controls.append((n,cap,float(low)))
        print("Decorated",decorated,"ground masses",ground,"two-row one-query floor",floor,
              "in units of 1e-20. Cold means and costs",cap_controls)
