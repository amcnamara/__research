"""Exact tag puncturing, product overlaps and clause histories with a polar-basis control."""

from collections import Counter
from fractions import Fraction as Q
from math import fsum, prod, sqrt


OLD_BITS = 4
WORDS = range(1 << OLD_BITS)
REPEATS = 2
START = (Q(4, 5), Q(3, 5))
MIDDLE = (Q(72, 97), Q(65, 97))
END = (Q(21, 29), Q(20, 29))
I2 = ((1, 0), (0, 1))
Z = ((1, 0), (0, -1))


def gf4_mul(x, y):
    """Polynomial basis 1,X with X^2=X+1."""
    answer = 0
    while y:
        if y & 1:
            answer ^= x
        x = (x << 1) ^ (7 if x & 2 else 0)
        y >>= 1
    return answer


def justesen_word(x):
    result = 0
    for a in range(4):
        value = (x & 3) ^ gf4_mul(a, x >> 2)
        result |= (value | (gf4_mul(a, value) << 2)) << (4 * a)
    return result


def rank(rows):
    pivots = [0] * OLD_BITS
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if not pivots[i]:
                pivots[i] = row
                break
            row ^= pivots[i]
    return sum(bool(p) for p in pivots)


def code_and_erasure():
    code = [justesen_word(x) for x in WORDS]
    rows = [sum(((code[1 << i] >> j) & 1) << i for i in range(OLD_BITS))
            for j in range(16)]
    assert code == [sum(((x & row).bit_count() % 2) << j for j, row in enumerate(rows))
                    for x in WORDS]
    spectrum = Counter(w.bit_count() for w in code[1:])
    d0 = min(spectrum)
    assert spectrum == {6: 6, 8: 8, 12: 1}
    deficient = Counter()
    for erased in range(1 << len(rows)):
        surviving = [row for j, row in enumerate(rows) if not erased >> j & 1]
        nullity = OLD_BITS - rank(surviving)
        invisible = sum((word & ~erased) == 0 for word in code)
        assert invisible == 1 << nullity
        if nullity:
            deficient[erased.bit_count()] += 1
    assert min(deficient) == d0 and deficient[d0] == spectrum[d0]

    def failure(single_erasure):
        # A base coordinate is missing iff every physical copy was erased.
        e = single_erasure**REPEATS
        prob = sum(count * e**k * (1-e)**(16-k) for k, count in deficient.items())
        union = sum(count * e**w for w, count in spectrum.items())
        assert 0 < prob < union <= (len(WORDS) - 1) * e**d0
        return prob

    return rows, REPEATS * d0, failure


def circuit(rows):
    # Each listed gate is functional. The two copies of every tag have separate
    # physical sites. AND is an extra definition and makes the full extension nonlinear.
    gates = [('and', 0, 1)]

    def gate(kind, *ports):
        dest = OLD_BITS + len(gates)
        gates.append((kind, *ports))
        return dest

    outputs = []
    for row in rows:
        ports = [i for i in range(OLD_BITS) if (row >> i) & 1]
        value = ports[0] if ports else gate('zero')
        for port in ports[1:]:
            value = gate('xor', value, port)
        outputs.append(value)
    tags = [gate('copy', value) for value in outputs for _ in range(REPEATS)]

    def extend(x):
        bits = [(x >> i) & 1 for i in range(OLD_BITS)]
        for kind, *ports in gates:
            inputs = [bits[i] for i in ports]
            if kind == 'zero':
                bit = 0
            elif kind == 'copy':
                bit, = inputs
            elif kind == 'xor':
                bit = inputs[0] ^ inputs[1]
            else:
                assert kind == 'and'
                bit = inputs[0] & inputs[1]
            bits.append(bit)
        tag_word = sum(bits[t] << j for j, t in enumerate(tags))
        want = justesen_word(x)
        assert all((tag_word >> j & 1) == (want >> (j // REPEATS) & 1)
                   for j in range(len(tags)))
        return sum(b << j for j, b in enumerate(bits))

    words = [extend(x) for x in WORDS]
    assert words[3] != words[1] ^ words[2]  # AND output witnesses nonlinearity.
    return words, tags, OLD_BITS + len(gates), outputs[0]


def spin(word, site):
    return 1 - 2 * ((word >> site) & 1)


def multiply2(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))


def forbidden(sites, bad_bits, angle):
    c, s = angle
    terms = {}
    for k, i in enumerate(sites):
        sign = spin(bad_bits, k)
        terms[i] = ((s*s, sign*c*s), (sign*c*s, c*c))
    return [(1, terms)]


def passing(projector):
    return [(1, {})] + [(-coef, factors) for coef, factors in projector]


def compose(second, first):
    combined = []
    for b, rightmost in first:
        for a, leftmost in second:
            sites = leftmost.keys() | rightmost.keys()
            combined.append((a*b, {i: multiply2(leftmost.get(i, I2), rightmost.get(i, I2))
                                   for i in sites}))
    return combined


def gram_block(words, n, terms, bra, ket):
    """B_bra^* (sum of tensor products) B_ket; spectator factors grouped exactly."""
    cb, sb = bra
    ck, sk = ket
    match, mismatch = cb*ck + sb*sk, cb*ck - sb*sk
    out = [[Q(0) for _ in words] for _ in words]
    for coef, factors in terms:
        active = sum(1 << i for i in factors)
        count = n - len(factors)
        spectator = [match**(count-j) * mismatch**j for j in range(count+1)]
        local = {}
        for i, ((a, b), (c, d)) in factors.items():
            for p in (1, -1):
                for q in (1, -1):
                    local[i, p, q] = cb*(a*ck + b*q*sk) + p*sb*(c*ck + d*q*sk)
        for y, v in enumerate(words):
            for x, w in enumerate(words):
                untouched_distance = ((v ^ w) & ~active).bit_count()
                out[y][x] += coef * spectator[untouched_distance] * prod(
                    local[i, spin(v, i), spin(w, i)] for i in factors)
    return out


def floats(a):
    return [[float(x) for x in row] for row in a]


def matmul(a, b):
    columns = list(zip(*b))
    return [[fsum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def diagonal(values):
    return [[v if i == j else 0.0 for j in range(len(values))] for i, v in enumerate(values)]


def frobenius_difference(a, b):
    return sqrt(fsum((x-y)**2 for ar, br in zip(a, b) for x, y in zip(ar, br)))


def inverse_sqrt(g):
    # Newton-Schulz in a tiny neighborhood of the identity. Check the defining
    # equation and the positive branch by the distance from the identity.
    identity = diagonal([1.0]*len(g))
    h = identity
    for _ in range(4):
        gh2 = matmul(g, matmul(h, h))
        update = [[(3*identity[i][j]-a)/2 for j, a in enumerate(row)]
                  for i, row in enumerate(gh2)]
        h = matmul(h, update)
    assert frobenius_difference(matmul(h, matmul(g, h)), identity) < 1e-13
    assert frobenius_difference(h, identity) < 1e-4
    return h


def largest_offdiagonal(a):
    return max(abs(v) for i, row in enumerate(a) for j, v in enumerate(row) if i != j)


def transport():
    rows, distance, rank_fail = code_and_erasure()
    words, tags, n, tag_source = circuit(rows)
    assert min(sum(((x ^ y) >> tag) & 1 for tag in tags)
               for i, x in enumerate(words) for y in words[:i]) == distance
    identity = [(1, {})]
    angles = (START, MIDDLE, END)
    gram = {a: gram_block(words, n, identity, a, a) for a in angles}
    polar = {a: inverse_sqrt(floats(gram[a])) for a in angles}
    lam = START[0]**2 - START[1]**2
    eta = (len(words) - 1) * lam**distance
    assert all(c*c + s*s == 1 and START[1]/START[0] <= s/c <= 1 for c, s in angles)
    assert len(set(map(sum, gram[START]))) > 1  # The vacuum polar correction is nontrivial.
    for a in angles:
        assert all(gram[a][x][x] == 1 for x in WORDS)
        assert max(sum(abs(v) for j, v in enumerate(row) if i != j)
                   for i, row in enumerate(gram[a])) <= eta

    # Independently evaluate cross-tilt tensor products one site at a time.
    cross = gram_block(words, n, identity, END, START)
    for i, vi in enumerate(words):
        for j, vj in enumerate(words):
            factors = (END[0]*START[0] + spin(vi, k)*spin(vj, k)*END[1]*START[1]
                       for k in range(n))
            assert cross[i][j] == prod(factors)

    old = forbidden((0, 1, 2), 0, START)
    raw = gram_block(words, n, old, START, START)
    coefficient = (2*START[0]*START[1])**6
    assert all(raw[x][y] == coefficient * gram[START][x][y] * ((x & 7) == (y & 7) == 0)
               for x in WORDS for y in WORDS)
    first = passing(old)
    # Actual copy clause forbids (source,tag,spare)=(1,0,1).
    copy = forbidden((tag_source, tags[0], 2), 5, START)
    assert all((w >> tag_source & 1) == (w >> tags[0] & 1) for w in words)
    assert all(v == 0 for row in gram_block(words, n, copy, START, START) for v in row)
    second = passing(copy)
    # A unitary entangling one tag with a root (CZ), with Z on every nontag.
    nontag_z = {i: Z for i in range(n) if i not in tags}
    occupied = ((0, 0), (0, 1))
    dense = compose([(1, {}), (-2, {0: occupied, tags[3]: occupied})], [(1, nontag_z)])
    physical_history = compose(second, first)
    # Noncommuting projectors: a direct physical history has a different
    # sandwich from a history reprojecting onto the intermediate code.
    backward = gram_block(words, n, compose(first, second), END, START)
    forward = gram_block(words, n, physical_history, END, START)
    assert forward != backward
    steps = [(identity, END, START, 0), (old, START, START, 0),
             (first, MIDDLE, START, 0), (second, END, MIDDLE, 1),
             (dense, MIDDLE, START, 1), (physical_history, END, START, 1)]
    results = []
    for terms, bra, ket, h in steps:
        a = gram_block(words, n, terms, bra, ket)
        assert largest_offdiagonal(a) <= lam**(distance-h)
        diag = diagonal([float(a[i][i]) for i in WORDS])
        logical = matmul(polar[bra], matmul(floats(a), polar[ket]))
        eps = (len(words)-1) * lam**(distance-h)
        assert frobenius_difference(logical, diag) <= float((eps+eta)/(1-eta))
        results.append((logical, diag, float(eps)))
    l1, d1, e1 = results[2]
    l2, d2, e2 = results[3]
    projected = matmul(l2, l1)
    diagonal_history = matmul(d2, d1)
    err = frobenius_difference(projected, diagonal_history)
    assert 0 < err <= 8*(e1+e2)
    assert frobenius_difference(projected, results[-1][0]) > 1e-6

    # Divide the logical vacuum amplitudes by their common physical factor c^N.
    logical_vacuum = [fsum(row) for row in polar[START]]
    norm = sqrt(fsum(v*v for v in logical_vacuum))
    assert len(words)/(1+float(eta)) <= norm*norm <= len(words)/(1-float(eta))
    vacuum = [v/norm for v in logical_vacuum]
    vacuum_error = sqrt(fsum((v-1/sqrt(len(words)))**2 for v in vacuum))
    assert 0 < vacuum_error <= 2*float(eta)

    # The true-product full-rank readout of every old word has equal success.
    # Since a full-rank partial assignment is compatible with just one old
    # word, the B-basis quadratic form for successful output x is s*|x><x|.
    # Direct POVM check on one full-rank conclusive pattern, erasing the other
    # 28 physical tags. This computes matrix entries independently of the rank law.
    pivots = []
    for j, row in enumerate(rows):
        if rank([rows[i] for i in pivots] + [row]) > len(pivots):
            pivots.append(j)
    assert len(pivots) == OLD_BITS
    t = END[1]/END[0]
    effects = {tag: ((1-t*t, 0), (0, 0)) for tag in tags}
    target = 13
    for j in pivots:
        tag = tags[REPEATS*j]
        v = spin(words[target], tag)
        effects[tag] = ((t*t/2, v*t/2), (v*t/2, Q(1, 2)))
    exact_effect = gram_block(words, n, [(1, effects)], END, END)
    erasure = END[0]**2 - END[1]**2
    atom = (1-erasure)**OLD_BITS * erasure**(len(tags)-OLD_BITS)
    assert all(v == (atom if i == j == target else 0)
               for i, row in enumerate(exact_effect) for j, v in enumerate(row))
    success = float(1 - rank_fail(erasure))
    final = matmul(projected, [[v] for v in vacuum])
    amplitudes = matmul(polar[END], final)
    probs = [success * a[0]**2 for a in amplitudes]
    assert sum(probs) <= fsum(a[0]**2 for a in final) + 1e-13
    assert max(probs) <= (sqrt(1+float(eta))/sqrt(len(words)) + 10*(e1+e2+float(eta)))**2
    assert probs[0] < probs[3]  # The old forbidden-row test actually rejects mass.
    at_start = START[1]/START[0]
    worst = rank_fail(1-at_start**2)  # Attained by the tag vacuum, also bounds every state.
    honest = rank_fail(lam)
    return n, distance, worst, honest, vacuum_error, err, probs[0], probs[3]


if __name__ == '__main__':
    n, distance, worst, honest, vacuum_error, err, rejected, preferred = transport()
    print(f"GF(4) Justesen [16,4,6]; 65536 erasure masks, six first rank failures; "
          f"repeated distance {distance} on 32 tags and {n} full circuit sites")
    print(f"Exact rank-failure probabilities at t=3/4: worst state {float(worst):.8g}, "
          f"true product {float(honest):.8g}")
    print(f"256 cross-tilt products and 256 raw-clause identities; six exact sandwiches; "
          f"polar vacuum error {vacuum_error:.5g}, projected history error {err:.5g}")
    print(f"Unnormalized full-rank readout after two enforced steps: "
          f"forbidden old word 0: {rejected:.7g}, passing old word 3: {preferred:.7g}")
