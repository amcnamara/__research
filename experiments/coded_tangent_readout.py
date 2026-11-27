"""Finite soft RS interpolation and coded weight-one Walsh readout over GF(8)."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from hamming_ball_masks import multiply


FIELD_SIZE = 8
FIELD_BITS = 3
MODULUS = 0b1011
MUL = [[multiply(a, b, FIELD_SIZE, MODULUS) for b in range(FIELD_SIZE)]
       for a in range(FIELD_SIZE)]
INVERSE = [0] + [next(y for y in range(1, FIELD_SIZE) if MUL[x][y] == 1)
                 for x in range(1, FIELD_SIZE)]


def power(x, exponent):
    answer = 1
    while exponent:
        if exponent & 1:
            answer = MUL[answer][x]
        x = MUL[x][x]
        exponent >>= 1
    return answer


def xor_sum(values):
    answer = 0
    for value in values:
        answer ^= value
    return answer


def evaluate(coefficients, address):
    value = 0
    for coefficient in reversed(coefficients):
        value = MUL[value][address] ^ coefficient
    return value


def add_term(polynomial, key, coefficient):
    updated = polynomial.get(key, 0) ^ coefficient
    if updated:
        polynomial[key] = updated
    elif key in polynomial:
        del polynomial[key]


def hasse_row(monomials, x, y, dx, dy):
    # In characteristic two, C(i,dx) is odd precisely when dx is a submask of i.
    return [MUL[power(x, i-dx)][power(y, j-dy)]
            if (i & dx) == dx and (j & dy) == dy else 0
            for i, j in monomials]


def echelon(rows, width):
    matrix = [r.copy() for r in rows]
    pivot_columns = []
    for col in range(width):
        row = len(pivot_columns)
        pivot = next((k for k in range(row, len(matrix)) if matrix[k][col]), None)
        if pivot is None:
            continue
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        inv = INVERSE[matrix[row][col]]
        matrix[row] = [MUL[inv][x] for x in matrix[row]]
        for k in range(row+1, len(matrix)):
            multiplier = matrix[k][col]
            if multiplier:
                matrix[k] = [v ^ MUL[multiplier][w] for v, w in zip(matrix[k], matrix[row])]
        pivot_columns.append(col)
    return matrix, pivot_columns


def kernel_word(rows, width):
    matrix, pivots = echelon(rows, width)
    free = next(j for j in range(width) if j not in pivots)
    vector = [int(j == free) for j in range(width)]
    for pivot, row in reversed(list(zip(pivots, matrix))):
        vector[pivot] = xor_sum(MUL[x][y] for x, y in zip(row[pivot+1:], vector[pivot+1:]))
    assert any(vector) and all(not xor_sum(MUL[x][y] for x, y in zip(row, vector)) for row in rows)
    return vector


def interpolate(points, k):
    """points is the sparse (evaluation address, symbol) -> multiplicity table."""
    cost = sum(m*(m+1)//2 for m in points.values())
    weighted_degree = 0
    while sum(weighted_degree-(k-1)*j+1 for j in range(weighted_degree//(k-1)+1)) <= cost:
        weighted_degree += 1
    monomials = sorted(((i, j) for j in range(weighted_degree//(k-1)+1)
                        for i in range(weighted_degree-(k-1)*j+1)),
                       key=lambda term: (term[0]+(k-1)*term[1], term[1]))
    rows = [hasse_row(monomials, x, y, dx, dy) for (x, y), m in points.items()
            for dx in range(m) for dy in range(m-dx)]
    vector = kernel_word(rows, len(monomials))
    poly = {ij: c for ij, c in zip(monomials, vector) if c}
    assert len(rows) == cost
    return poly, weighted_degree, cost, len(monomials)


def substitute_initial(poly, value):
    """Q(X,value+XY) divided by its common X-power, for prefix root finding."""
    result = {}
    for (i, j), coefficient in poly.items():
        for u in range(j+1):
            if u & j == u:
                add_term(result, (i+u, u), MUL[coefficient][power(value, j-u)])
    assert result
    low = min(i for i, _ in result)
    return {(i-low, j): c for (i, j), c in result.items()}


def compose_at_word(poly, word):
    degree_y = max(j for _, j in poly)
    powers = [{0: 1}]
    for _ in range(degree_y):
        nxt = {}
        for i, c in powers[-1].items():
            for j, v in enumerate(word):
                add_term(nxt, i+j, MUL[c][v])
        powers.append(nxt)
    result = {}
    for (i, j), c in poly.items():
        for u, value in powers[j].items():
            add_term(result, i+u, MUL[c][value])
    return result


def prefix_roots(poly, k):
    """Roth-Ruckenstein branching, with formal polynomial verification of leaves."""
    low = min(i for i, _ in poly)
    start = {(i-low, j): c for (i, j), c in poly.items()}
    level = [((), start)]
    sizes = []
    for _ in range(k):
        following = []
        for prefix, current in level:
            for a in range(FIELD_SIZE):
                at_zero = xor_sum(MUL[c][power(a, j)] for (i, j), c in current.items() if i == 0)
                if at_zero == 0:
                    following.append((prefix + (a,), substitute_initial(current, a)))
        level = following
        sizes.append(len(level))
    roots = {prefix for prefix, _ in level if not compose_at_word(poly, prefix)}
    return roots, sizes


def shift_monomial(i, j, x, y):
    """Formal translation via repeated multiplication, independent of Hasse rows."""
    result = {(0, 0): 1}
    for ix, iy, value, count in ((1, 0, x, i), (0, 1, y, j)):
        for _ in range(count):
            following = {}
            for (a, b), c in result.items():
                add_term(following, (a+ix, b+iy), c)
                add_term(following, (a, b), MUL[c][value])
            result = following
    return result


def verify_multiplicities(poly, points):
    checks = 0
    for (x, y), m in points.items():
        translated = {}
        for (i, j), c in poly.items():
            for key, value in shift_monomial(i, j, x, y).items():
                add_term(translated, key, MUL[c][value])
        assert all((i+j >= m) for i, j in translated)
        checks += m*(m+1)//2
    return checks


def scalar_product(a, value):
    # Ordinary bit dot in fixed coordinates, equivalently the trace pairing
    # when the mask index uses the corresponding dual basis.
    return (a & value).bit_count() % 2


def noisy_interpolation(addresses, target):
    k, length = len(target), len(addresses)
    true_values = [evaluate(target, j) for j in addresses]
    rows = [(4, 1)]*2 + [(3, 4)]*2 + [(2, 3)]*2
    amplitudes = {(j, y): w for j, val, (good, bad) in zip(addresses, true_values, rows)
                  for y, w in ((val, good), (val ^ 1, bad))}
    z = sum(w*w for w in amplitudes.values())
    mass = {p: Fraction(w*w, z) for p, w in amplitudes.items()}
    assert sum(mass.values()) == 1
    assert len({sum(v for (i, _), v in mass.items() if i == j) for j in addresses}) > 1
    hard_hits = sum(max(range(FIELD_SIZE), key=lambda y: mass.get((j, y), 0)) == val
                    for j, val in zip(addresses, true_values))
    assert hard_hits == 2 < k
    fidelity_score = Fraction(sum(good for good, _ in rows)**2, length*z)
    assert fidelity_score == Fraction(27, 55) > (1+Fraction(2, 5)) * Fraction(k-1, length)
    # Reversing alternating amplitude phases destroys the actual coherent
    # overlap without changing any measured probability or the decoder's list.
    assert sum((-1)**i * good for i, (good, _) in enumerate(rows)) == 0
    scale = 11
    multiplicities = {point: isqrt((scale*scale*p.numerator)//p.denominator) for point, p in mass.items()}
    poly, d, cost, monomials = interpolate(multiplicities, k)
    assert verify_multiplicities(poly, multiplicities) == cost
    target_score = sum(multiplicities[j, val] for j, val in zip(addresses, true_values))
    assert target_score > d
    roots, level_sizes = prefix_roots(poly, k)
    words = list(product(range(FIELD_SIZE), repeat=k))
    direct = {word for word in words if not compose_at_word(poly, word)}
    eligible = {word for word in words
                if sum(multiplicities.get((j, evaluate(word, j)), 0) for j in addresses) > d}
    assert target in eligible and eligible <= roots == direct
    return hard_hits, fidelity_score, target_score, d, cost, monomials, len(roots), level_sizes


def ambiguity(addresses, target):
    k, length = len(target), len(addresses)
    words = list(product(range(FIELD_SIZE), repeat=k))
    counts = []
    for known in (1, k-1):
        # The measured pair distribution is uniform on just these known
        # evaluation symbols. At address 0 it fixes only the constant coefficient.
        pins = [(j, evaluate(target, j)) for j in addresses[:known]]
        matches = [word for word in words if all(evaluate(word, j) == y for j, y in pins)]
        assert len(matches) == FIELD_SIZE**(k-known)
        score = Fraction(known, length)  # each pinned atom has mass 1/known
        assert (score < Fraction(k-1, length)) == (known < k-1)
        counts.append(len(matches))
    return counts


def tag_transform(addresses, k):
    length = len(addresses)
    comparisons = 0
    for word in product(range(FIELD_SIZE), repeat=k):
        for j in addresses:
            answer = evaluate(word, j)
            phase = [(-1)**scalar_product(a, answer) for a in range(FIELD_SIZE)]
            # Numerator of the transformed conditional weight-one amplitude;
            # its omitted denominator is q*sqrt(L) for every pair (j,y).
            for y in range(FIELD_SIZE):
                coefficient = sum(v * (-1)**scalar_product(a, y) for a, v in enumerate(phase))
                assert coefficient == FIELD_SIZE * int(y == answer)
                comparisons += 1
        assert sum(Fraction(1, length) for _ in addresses) == 1
    return comparisons


def interpolate_symbols(samples, k):
    chosen = list(dict(samples).items())
    if len(chosen) < k:
        return None
    equations = [[power(j, exponent) for exponent in range(k)] + [value] for j, value in chosen[:k]]
    matrix, pivots = echelon(equations, k)
    assert len(pivots) == k
    result = [0]*k
    for kcol in reversed(range(k)):
        result[kcol] = matrix[kcol][-1] ^ xor_sum(MUL[c][v] for c, v in zip(matrix[kcol][kcol+1:-1], result[kcol+1:]))
    return tuple(result)


def isolated_product_collection(addresses, target):
    k, length = len(target), len(addresses)
    field_basis = [1 << i for i in range(FIELD_BITS)]
    target_values = {j: evaluate(target, j) for j in addresses}
    # Message bits and all L*q tags are the physical sites in this small
    # isolated linear verifier. Each tag has its unique parity extension.
    def tags(word):
        return tuple(scalar_product(a, evaluate(word, j)) for j in addresses for a in range(FIELD_SIZE))

    target_tags = tags(target)
    pins = [i*FIELD_SIZE+a for i in range(k) for a in field_basis]
    models = [w for w in product(range(FIELD_SIZE), repeat=k)
              if all(tags(w)[i] == target_tags[i] for i in pins)]
    assert models == [target]
    tag_sites = FIELD_SIZE*length
    total_sites = tag_sites+FIELD_BITS*k
    t2 = Fraction(1, total_sites)
    tag_probability = tag_sites*t2/(1+t2)**tag_sites
    global_probability = tag_sites*t2/(1+t2)**total_sites
    assert global_probability == tag_probability/(1+t2)**(total_sites-tag_sites) < tag_probability
    # Directly sum all coefficient-sector choices for unmeasured message bits.
    assert (sum(comb(total_sites-tag_sites, r) * tag_sites * t2**(1+r)
                for r in range(total_sites-tag_sites+1))/(1+t2)**total_sites) == tag_probability
    assert all(interpolate_symbols([(j, target_values[j]) for j in subset], k) == target
               for subset in combinations(addresses, k))

    draws = 5
    good = sum(len(set(selected)) >= k for selected in product(addresses, repeat=draws))
    coupon_probability = Fraction(good, length**draws)
    assert k == 3 and good == length**draws - length - comb(length, 2)*(2**draws-2)

    # Simulate repeated independent product measurements at the global
    # weight-one-and-tag rate; a rejected copy returns no evaluation symbol.
    rng = Random(2409)
    earned = {}
    attempts = 0
    while len(earned) < k and attempts < 300:
        attempts += 1
        if rng.randrange(global_probability.denominator) < global_probability.numerator:
            j = rng.choice(addresses)
            earned[j] = target_values[j]
    assert len(earned) == k and interpolate_symbols(earned.items(), k) == target
    return total_sites, tag_sites, attempts, coupon_probability


def guarded_countercontrols(addresses, true_word):
    # Three proper ternary tables on disjoint old coefficient groups, each
    # forbidding seven of its rows, leave exactly one old message. Adding the
    # missing forbidden row on the first group makes an honest NO instance.
    old = [(i, b) for i, coefficient in enumerate(true_word)
           for b in range(FIELD_SIZE) if b != coefficient]
    false = (true_word[0] ^ 1,) + true_word[1:]
    candidates = list(product(range(FIELD_SIZE), repeat=len(true_word)))

    def failures(clauses, word):
        return sum(word[i] == b for i, b in clauses)

    assert [w for w in candidates if not failures(old, w)] == [true_word]
    no = old + [(0, true_word[0])]
    assert all(failures(no, w) for w in candidates)
    assert failures(old, false) and failures(no, false)
    # Opposite private checks only test the exact-completion behavior here.
    # The asymptotic near-energy theorem uses the expanding frustrated blocks.
    for clause_passes in (False, True):
        allowed = [y for y in (0, 1)
                   if (clause_passes or y == 0) and (clause_passes or y == 1)
                   and (not clause_passes or y == 0)]
        assert allowed == ([0] if clause_passes else [])

    observed = {j: evaluate(false, j) for j in addresses}
    recovered = interpolate_symbols(observed.items(), len(false))
    assert recovered == false and failures(old, recovered) > 0
    scores = {w: Fraction(sum(evaluate(w, j) == observed[j] for j in addresses), len(addresses)) ** 2
              for w in candidates}
    bound = Fraction(len(true_word)-1, len(addresses)) ** 2
    assert scores[false] == 1 and max(scores[w] for w in candidates if w != false) == bound
    assert scores[true_word] <= bound < Fraction(len(true_word)-1, len(addresses))
    return len(candidates)-1, bound


def ternary_boundary_control():
    # Two fixed root/tag bits and one nonconstant five-bit register. Its two
    # positive local atoms both satisfy the active private ternary.
    n, block, cutoff = 7, 0b1111100, 3
    atoms = [(0b00101, 1), (0b11010, 2)]
    fixed = 0b01
    basis_words = [(fixed | (y << 2), power) for y, power in atoms]
    tests = [((2, 3, 4), 0), ((0, 2, 4), 0), ((1, 3, 5), 1)]
    assert all(sum(((word >> site) & 1) << i for i, site in enumerate(scope)) != bad
               for word, _ in basis_words for scope, bad in tests)
    t = Fraction(1, 3)
    mu = [sum(power*(-1)**((s & w).bit_count()) for w, power in basis_words)/Fraction(3)
          for s in range(1 << n)]
    trial = [t**s.bit_count() * m if (s & block).bit_count() <= cutoff else 0 for s, m in enumerate(mu)]
    total_norm = sum(a*a for a in trial)
    interior = mixed = 0
    for scope, bad in tests:
        e = sum(1 << k for k in scope)
        numerator = boundary = Fraction(0)
        surviving_interior = 0
        for exterior in range(1 << n):
            if exterior & e:
                continue
            local_indices = [exterior | sum(((a >> i) & 1) << k for i, k in enumerate(scope))
                             for a in range(8)]
            good = [((s & block).bit_count() <= cutoff) for s in local_indices]
            weights = [t**(3-a.bit_count()) * (-1)**((a & bad).bit_count()) for a in range(8)]
            contraction = sum(v*trial[s] for v, s in zip(weights, local_indices))
            if all(good):
                assert contraction == 0
                surviving_interior += 1
            elif any(good):
                boundary += sum(trial[s]**2 for s in local_indices)
                assert all((s & block).bit_count() > cutoff-3 for s, ok in zip(local_indices, good) if ok)
                mixed += 1
            else:
                assert contraction == 0
            numerator += contraction**2/(1+t*t)**3
        assert surviving_interior > 0
        interior += surviving_interior
        assert numerator/total_norm <= boundary/total_norm
        if scope == tests[0][0]:
            assert numerator > 0
        else:
            assert numerator == 0 and boundary > 0
    return interior, mixed


def main():
    addresses = tuple(range(6))
    target = (5, 3, 6)
    hits, score, weight, degree, cost, cols, roots, levels = noisy_interpolation(addresses, target)
    print(f"GF(8) soft input: {hits}/6 hard-symbol hits, fidelity score {score}, multiplicity {weight} > D={degree}")
    print(f"{cost} Hasse conditions, {cols} monomials; prefix sizes {levels}, {roots} formal roots vs all 512 messages")
    print(f"Point mass and known two-evaluation prefix leave {ambiguity(addresses, target)} matching messages")
    print(f"{tag_transform(addresses, len(target))} exact conditional one-excitation Walsh amplitudes")
    words, bound = guarded_countercontrols(addresses, target)
    interior, mixed = ternary_boundary_control()
    print(f"Perfect wrong code on isolated YES and NO; {words} other messages have normalized score at most {bound}")
    print(f"Raw ternary projectors: {interior} canceled interior blocks, {mixed} mixed blocks, positive private energy")
    n, m, attempts, coupon = isolated_product_collection(addresses, target)
    print(f"Isolated {n}-site product with {m} tag sites: recovered after {attempts} copies; "
          f"five accepted draws collect three symbols with probability {coupon}")


if __name__ == "__main__":
    main()
