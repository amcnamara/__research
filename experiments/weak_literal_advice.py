"""Finite controls for BCH hard-bit predictions, RS list recovery and Walsh mixtures."""

from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import atanh, comb, log
from operator import xor
from random import Random

from witness_pencils import gf_mul


class Field:
    def __init__(self, modulus):
        self.q = 1 << (modulus.bit_length() - 1)
        self.table = [[gf_mul(x, y, modulus) for y in range(self.q)] for x in range(self.q)]
        # Check that every nonzero element has multiplicative order dividing q-1.
        assert all(self.power(x, self.q-1) == 1 for x in range(1, self.q))

    def power(self, x, d):
        value = 1
        while d:
            if d & 1:
                value = self.table[value][x]
            x = self.table[x][x]
            d >>= 1
        return value

    def evaluate(self, coefs, x):
        value = 0
        for c in reversed(coefs):
            value = self.table[value][x] ^ c
        return value


def binary_code(field, t):
    """Index the t binary-field words by concatenating their coefficient bits."""
    codes = []
    bits = field.q.bit_length() - 1
    for symbol in range(field.q**t):
        coeffs = [(symbol >> (bits*i)) % field.q for i in range(t)]
        word = 0
        for x in range(1, field.q):
            value = reduce(xor, (field.table[a][field.power(x, 2*i+1)]
                                 for i, a in enumerate(coeffs)), 0)
            trace = reduce(xor, (field.power(value, 1 << j) for j in range(bits)), 0)
            assert trace in (0, 1)
            word |= trace << (x-1)
        codes.append(word)
    return codes


def check_moments(field, t):
    codes = binary_code(field, t)
    K = field.q - 1
    moment = K if t == 1 else 3*K*K - 2*K
    gaussian_bound = K if t == 1 else 3*K*K
    centers = range(1 << K)
    # Each threshold is an attainable positive signed sum. The stored symbol
    # sets implement positive correlation, while the tail also checks absolute bias.
    masks = {}
    for center in centers:
        scores = [K - 2*(center ^ word).bit_count() for word in codes]
        assert sum(s**(2*t) for s in scores) == len(codes)*moment
        for threshold in range(1, K+1, 2):
            masks[center, threshold] = sum(1 << i for i, s in enumerate(scores) if s >= threshold)
            tail_size = sum(abs(s) >= threshold for s in scores)
            assert tail_size * threshold**(2*t) <= len(codes)*gaussian_bound
    pairs = 0
    for a, b in combinations_with_replacement(centers, 2):
        for threshold in range(1, K+1, 2):
            u, v = masks[a, threshold], masks[b, threshold]
            size = (u | v).bit_count()
            assert size <= u.bit_count()+v.bit_count()
            assert size * threshold**(2*t) <= 2*len(codes)*gaussian_bound
            pairs += 1
    return codes, len(centers), pairs


def kernel_vector(rows, width, field):
    """One nonzero right-kernel vector, using arithmetic in the outer field."""
    matrix = [row.copy() for row in rows]
    pivots = []
    for col in range(width):
        i = len(pivots)
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][col]), None)
        if pivot is None:
            continue
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        scale = field.power(matrix[i][col], field.q - 2)
        matrix[i] = [field.table[v][scale] for v in matrix[i]]
        for j, row in enumerate(matrix):
            if j != i and row[col]:
                scale = row[col]
                matrix[j] = [v ^ field.table[scale][w] for v, w in zip(row, matrix[i])]
        pivots.append(col)
    free = next(j for j in range(width) if j not in pivots)
    answer = [0]*width
    answer[free] = 1
    for i, col in enumerate(pivots):
        answer[col] = matrix[i][free]
    assert all(reduce(xor, (field.table[v][w] for v, w in zip(row, answer)), 0) == 0
               for row in rows)
    return answer


def interpolate(lists, k, field):
    # Multiplicity r means all r(r+1)/2 bivariate Hasse derivatives vanish.
    cost = sum(comb(r+1, 2) for row in lists for r in row.values())
    D = 0
    while True:
        terms = [(a, b) for b in range(D//(k-1)+1) for a in range(D-(k-1)*b+1)]
        if len(terms) > cost:
            break
        D += 1
    equations = []
    for x, row in enumerate(lists):
        for y, r in row.items():
            for u in range(r):
                for v in range(r-u):
                    equations.append([
                        field.table[field.power(x, a-u)][field.power(y, b-v)]
                        if a >= u and b >= v and (a & u) == u and (b & v) == v else 0
                        for a, b in terms])
    assert len(equations) == cost
    vector = kernel_vector(equations, len(terms), field)
    return D, {p: value for p, value in zip(terms, vector) if value}


def expand_at(Q, c, field):
    """Compute Q(X,c+XY) exactly, optionally leaving a power of X to cancel."""
    out = Counter()
    for (a, b), coeff in Q.items():
        for j in range(b+1):
            if (b & j) == j:
                out[a+j, j] ^= field.table[coeff][field.power(c, b-j)]
    return {key: value for key, value in out.items() if value}


def polynomial_roots(Q, k, field, expand=expand_at):
    """Enumerate the first k coefficients by power-series lifting in the supplied field."""
    pending, roots = [(Q, ())], set()
    while pending:
        poly, prefix = pending.pop()
        if len(prefix) == k:
            # Common powers of X do not change whether Y=0 is a polynomial root.
            if all(b for _, b in poly):
                roots.add(prefix)
            continue
        shift = min(a for a, _ in poly)
        normalized = {(a-shift, b): v for (a, b), v in poly.items()}
        at_zero = [normalized.get((0, b), 0) for b in range(1+max(b for _, b in poly))]
        for c in range(field.q):
            if field.evaluate(at_zero, c) == 0:
                pending.append((expand(normalized, c, field), prefix+(c,)))
    return roots


def compose(Q, message, field):
    # Direct dense univariate arithmetic independently tests each factor.
    powers = [[1]]
    for _ in range(max(b for _, b in Q)):
        previous = powers[-1]
        coeffs = [0]*(len(previous) + len(message)-1)
        for i, v in enumerate(previous):
            for j, w in enumerate(message):
                coeffs[i+j] ^= field.table[v][w]
        powers.append(coeffs)
    result = Counter()
    for (a, b), coeff in Q.items():
        for j, v in enumerate(powers[b]):
            result[a+j] ^= field.table[v][coeff]
    return any(result.values())


def rs_fixture(field, codes, k, mode):
    """Build *binary centers* independently per call, then infer all symbol lists."""
    K = 7
    messages = list(product(range(field.q), repeat=k))
    planted, decoy = tuple(range(1, k+1)), tuple(range(3, k+3))
    outputs = []
    for x in range(min(field.q, 16)):
        a, b = field.evaluate(planted, x), field.evaluate(decoy, x)
        if mode == "incoherent":
            symbols = [field.table[x][x]]  # Each evaluation individually feasible.
        elif mode == "ambiguous":
            symbols = [a]
        elif mode == "two messages":
            symbols = [a, b]
        else:
            symbols = [a, a, b] if x % 4 != 3 else [b]
        roll = x % len(symbols)
        symbols = symbols[roll:] + symbols[:roll]
        # Two centers predicting the same hard symbol can be distinct. The
        # seed/position of its good expert varies from call to call.
        outputs.append([codes[s] ^ (1 << ((x+i) % K)) for i, s in enumerate(symbols)])
    multiplicities = []
    for centers in outputs:
        supports = [set(i for i, w in enumerate(codes) if K - 2*(w ^ center).bit_count() >= 5)
                    for center in centers]
        counter = Counter(i for support in supports for i in support)
        assert set(counter) == set().union(*supports)
        if mode == "ambiguous":
            assert len(counter) == 7  # One noisy center leaves seven outer symbols.
        multiplicities.append(counter)
    result = []
    for soft in (False, True):
        lists = multiplicities if soft else [{y: 1 for y in row} for row in multiplicities]
        D, Q = interpolate(lists, k, field)
        recovered = polynomial_roots(Q, k, field)
        assert recovered == {p for p in messages if not compose(Q, p, field)}
        def score(p):
            return sum(row.get(field.evaluate(p, x), 0) for x, row in enumerate(lists))
        qualifying = {p for p in messages if score(p) > D}
        assert qualifying <= recovered
        if mode == "two messages":
            assert {planted, decoy} <= qualifying
        elif mode == "incoherent":
            assert not qualifying and max(map(score, messages)) <= 2
        else:
            assert planted in qualifying
        result.append((mode, soft, D, len(qualifying), len(recovered), len(messages)))
    return result


def walsh_controls():
    words = 0
    tight = 0
    for n in (1, 2, 3, 4, 5, 7, 8, 9, 16):
        width = 1 << (n-1).bit_length()
        hadamard = [[(-1)**((j & x).bit_count() % 2) for x in range(n)] for j in range(width)]
        # Exhaust through nine sites; at 16 test every affine sign modulation
        # of a bent function, including both global signs.
        if n < 16:
            signs = product((-1, 1), repeat=n)
        else:
            bent = [(-1)**(((x & 3) == 3) ^ ((x & 12) == 12)) for x in range(n)]
            signs = ([g*a*b for a, b in zip(bent, h)] for h in hadamard for g in (-1, 1))
        for w in signs:
            # Signed expert j receives rational probability |a_j| / sum |a_j|.
            coeffs = [sum(h_i*w_i for h_i, w_i in zip(h, w)) for h in hadamard]
            mass = sum(map(abs, coeffs))
            assert sum(c*c for c in coeffs) == width*n
            assert mass**2 <= width**2*n
            for i in range(n):
                prediction = sum(c*h[i] for c, h in zip(coeffs, hadamard))
                assert w[i]*prediction == width
                assert n*prediction**2 >= mass**2
            if mass**2 == width**2*n:
                # Even optimizing over all mixtures, the worst-site bias is at
                # most the best expert's average signed bias on this particular word.
                assert n*max(map(abs, coeffs))**2 == n**2
                tight += 1
            words += 1
    return words, tight


def grouped_support_controls():
    rng = Random(5883)
    cases = moments = 0
    support_sizes = []
    for modulus, b in ((0b1011, 2), (0b10011, 3), (0b10011, 4)):
        field = Field(modulus)
        n = field.q-1
        seeds = binary_code(field, 2)
        groups = [list(range(n*j//b, n*(j+1)//b)) for j in range(b)]
        masks = [sum(1 << i for i in g) for g in groups]
        flips = [sum(mask for j, mask in enumerate(masks) if signs >> j & 1)
                 for signs in range(1 << b)]
        experts = {seed ^ flip for seed, flip in product(seeds, flips)}
        if n == 15:
            assert len(experts) < 1 << n
        support_sizes.append((n, b, len(experts)))
        # At seven sites test the entire ternary grid of linear functionals.
        # The larger controls include unequal integer weights and sparse vectors.
        if n == 7:
            directions = product(range(-1, 2), repeat=n)
        else:
            directions = [[0]*n, [1]*n, list(range(-7, 8))]
            directions.extend([int(i == j) for i in range(n)] for j in range(n))
            directions.extend([rng.randint(-5, 5) for _ in range(n)] for _ in range(36))
        max_block = max(map(len, groups))
        for v in directions:
            means = [0]*len(seeds)
            # Dot product against a group-flipped row is a sum of signed block
            # totals. Compute the same support directly from the final row set below.
            for g in groups:
                block = [sum((-1 if seed >> i & 1 else 1)*v[i] for i in g) for seed in seeds]
                square = sum(v[i]**2 for i in g)
                fourth = 3*square**2 - 2*sum(v[i]**4 for i in g)
                assert sum(z**2 for z in block) == len(seeds)*square
                assert sum(z**4 for z in block) == len(seeds)*fourth
                absolute = sum(map(abs, block))
                assert 3*absolute**2 >= len(seeds)**2*square
                # Check the sharper second/fourth moment interpolation as well.
                assert absolute**2*fourth >= len(seeds)**2*square**3
                means = [m+abs(z) for m, z in zip(means, block)]
                moments += 1
            direct = max(sum((-1 if e >> i & 1 else 1)*a for i, a in enumerate(v))
                         for e in experts)
            l1 = sum(map(abs, v))
            assert direct == max(means)
            assert 3*max_block*sum(means)**2 >= len(seeds)**2*l1**2
            assert 3*max_block*direct**2 >= l1**2
            cases += 1
    return cases, moments, support_sizes


def prefix_compression_controls():
    # The roots are actual six-bit CNFs, including overlapping clauses, a formula
    # with three admissible prefixes, and a contradiction. Table indices fill
    # the low-order bits; their unused patterns decode to the first listed label.
    def forbid(bits):
        return tuple(-(i+1) if bits >> i & 1 else i+1 for i in range(3))
    guarded = tuple(forbid(i) for i in range(8) if i not in (1, 3, 6))
    common = ((1, -4, 5), (-2, 4, 6), (-3, -5, -6))
    formulas = [common, guarded+common+((-4,),), tuple(forbid(i) for i in range(8))]
    raw_sets = [{w for w in range(64) if all(any(bool(w >> (abs(i)-1) & 1) == (i > 0)
                                                for i in row) for row in formula)}
                for formula in formulas]
    assert {w & 7 for w in raw_sets[1]} == {1, 3, 6} and not raw_sets[2]
    table_lists = [labels for size in range(1, 5) for labels in combinations(range(8), size)]

    def decoder(labels, in_bits):
        bits = (len(labels)-1).bit_length()
        entries = list(labels)+[labels[0]]*((1 << bits)-len(labels))
        mapping = [entries[w % (1 << bits)] | ((w >> bits) << 3)
                   for w in range(1 << (in_bits-3+bits))]
        assert {v & 7 for v in mapping} == set(labels)
        assert all(entries[j] == labels[0] for j in range(len(labels), len(entries)))
        return in_bits-3+bits, mapping

    # The second selected block can straddle first-stage index bits and original
    # suffix bits. Restrict this actual verifier, including all duplicate aliases.
    second = {width: [(labels, decoder(labels, width)[1]) for labels in table_lists]
              for width in (3, 4, 5)}
    trials = full_survivals = partial_survivals = rejections = 0
    for first_labels in table_lists:
        width, first = decoder(first_labels, 6)
        for original in raw_sets:
            mid = {w for w, old in enumerate(first) if old in original}
            assert {first[w] for w in mid} == {old for old in original if old & 7 in first_labels}
            for labels, mapping in second[width]:
                retained = {first[v] for v in mid if v & 7 in labels}
                checked = {first[v] for v in mapping if first[v] in original}
                assert checked == retained
                trials += 1
                if not checked:
                    rejections += 1
                elif checked == original:
                    full_survivals += 1
                else:
                    partial_survivals += 1
    assert min(full_survivals, partial_survivals, rejections) > 0
    return trials, full_survivals, partial_survivals, rejections


def entropy_pinning_controls():
    # A majority of three independently indexed Walsh characters. Every single
    # expert fails some of the original proper rows.
    sites = 8
    experts = [tuple(sign * (-1 if (mask & j).bit_count() % 2 else 1)
                     for j in range(sites))
               for mask in range(sites) for sign in (1, -1)]
    targets = 0
    steps = 0
    for directions in ((1, 2, 4), (1, 3, 5), (2, 3, 6), (1, 4, 6)):
        support = [2*a for a in directions]
        mean = [sum(experts[a][j] for a in support)/3 for j in range(sites)]
        target = tuple(1 if x > 0 else -1 for x in mean)
        clauses = []
        for base in (0, 3, 5):
            group = tuple(range(base, base+3))
            for bad in product((-1, 1), repeat=3):
                if bad != tuple(target[j] for j in group):
                    clauses.append(tuple((j, -z) for j, z in zip(group, bad)))

        def passes(word):
            return all(any(word[j] == b for j, b in c) for c in clauses)

        assert passes(target) and not any(passes(h) for h in experts)

        def failed(weights, pins):
            predicted = tuple(pins.get(j, 1 if sum(w*h[j] for w,h in zip(weights, experts)) >= 0 else -1)
                              for j in range(sites))
            return next((row for row in clauses if all(predicted[j] != b for j,b in row)), None)

        def update(weights, j, b):
            # Integer numerator of 1 + b h_j/3.
            return [w*(3+b*h[j]) for h,w in zip(experts,weights)]

        def kl(weights):
            return sum(log(sum(weights)/(3*weights[a])) for a in support)/3

        eta = 1/3
        psi = (1+eta)*log(1+eta)/2 + (1-eta)*log(1-eta)/2
        weights = [1]*len(experts)
        pins = {}
        while (row := failed(weights, pins)) is not None:
            j, b = next((j,b) for j,b in row if target[j] == b)
            assert j not in pins
            old_kl = kl(weights)
            weights = update(weights,j,b)
            assert old_kl-kl(weights) >= psi-(eta-mean[j]*b)*atanh(eta)-1e-12
            pins[j] = b
            steps += 1
        # Simulate the actual unaided branching algorithm as well.
        frontier = [({},[1]*len(experts))]
        searched = False
        while frontier:
            pins, weights = frontier.pop()
            row = failed(weights, pins)
            if row is None:
                searched = True
                break
            for j,b in row:
                if j not in pins:
                    frontier.append(({**pins, j:b}, update(weights,j,b)))
        assert searched
        targets += 1
    return targets, steps


def folded_hamming_control():
    from fractions import Fraction
    from folded_literal_advice import (compile_probes, field_power, field_roots, inner_signs,
                                       null_vector, poly_div, small, symbol, trim)

    messages = range(64)
    planted, decoy = 25, 24  # Only the planted message satisfies the old OR.
    codes = [inner_signs(v) for v in messages]
    formula, groups = compile_probes(planted, codes)
    actual = [2*int(value)-1 for value in formula.word]
    candidates = [actual.copy(), actual.copy()]
    probes = {site for group in groups for site in group}
    # Include every physical site in the Hamming comparison. Off the marked
    # probes the signs cancel to within one, even though many work wires fail.
    for j, site in enumerate(i for i in range(1, len(actual)+1) if i not in probes):
        candidates[j % 2][site-1] *= -1
    for x, group in enumerate(groups):
        true_code = codes[symbol(planted, x)]
        other = codes[symbol(decoy, x)]
        assert [actual[i-1] for i in group] == list(true_code)
        for j, site in enumerate(group):
            if x < 6:
                flip_count = (0, 1, 3, 6, 9, 10)[x]
                candidates[0][site-1] = true_code[j]*(-1 if j < flip_count else 1)
            else:
                candidates[0][site-1] = other[j] if x == 6 else -true_code[j]
            candidates[1][site-1] = other[j] if x < 4 else -other[j]
    N = len(actual)
    physical = [sum(a*b for a, b in zip(row, actual)) for row in candidates]
    distances = [sum(a != b for a, b in zip(row, actual)) for row in candidates]
    assert all(N-2*d == z for d, z in zip(distances, physical))
    for row in candidates:
        assert any(all(row[abs(lit)-1] != (1 if lit > 0 else -1) for lit in clause)
                   for clause in formula.clauses)
    scores = [[[sum(row[i-1]*bit for i, bit in zip(group, code)) for code in codes]
               for row in candidates] for group in groups]
    truth_profile = [per_point[0][symbol(planted, x)] for x, per_point in enumerate(scores)]
    assert truth_profile == [63, 61, 57, 51, 45, 43, -1, -63]
    assert sum(truth_profile) == 256 and physical[0] == 255
    gamma = Fraction(sum(truth_profile), len(probes))
    # A decoder can enumerate every dyadic pair. Audit the best pair on the
    # planted candidate, then form its lists solely from the candidate bits.
    dyadics = [Fraction(1, 1 << i) for i in range(N.bit_length()+1)]
    _, eta, beta = max((eta*beta, eta, beta) for eta in dyadics for beta in dyadics
                       if sum(z >= 63*beta for z in truth_profile) >= eta*len(groups))
    assert eta == beta == Fraction(1, 2)
    assert eta*beta >= gamma/(2*N.bit_length())
    lists = [{v for v in messages if any(row[v] >= 63*beta for row in point)}
             for point in scores]
    agrees = {x for x, keep in enumerate(lists) if symbol(planted, x) in keep}
    assert agrees == set(range(6))
    assert [len(keep) for keep in lists] == [2, 2, 2, 2, 1, 1, 1, 0]

    # Both folded components are affine in X. The box truncated to weighted
    # degree three guarantees recovery from any four of the eight positions.
    terms = [(a, b, c) for b, c in product(range(2), repeat=2) for a in range(4-b-c)]
    matrix = []
    for x, keep in enumerate(lists):
        for v in keep:
            y, z = v & 7, v >> 3
            matrix.append([small(field_power(x, a, small),
                                 small(field_power(y, b, small), field_power(z, c, small)))
                           for a, b, c in terms])
    assert len(matrix) == 11 < len(terms) == 12 and max(map(sum, terms)) < eta*len(groups)
    coefs = null_vector(matrix)
    polys = [[0]*4 for _ in range(4)]
    for (a, b, c), value in zip(terms, coefs):
        polys[b+2*c][a] = value
    while True:
        parts = [poly_div(p, [1, 1, 1], small, 8) for p in polys]
        if any(rem for _, rem in parts):
            break
        polys = [quot for quot, _ in parts]
    residue = [sum(v << (3*i) for i, v in enumerate(rem)) for _, rem in parts]
    roots = field_roots(trim(residue))
    def enough(message):
        return sum(symbol(message, x) in keep for x, keep in enumerate(lists)) >= eta*len(groups)
    consistent = {m for m in roots if enough(m)}
    assert consistent == {m for m in messages if enough(m)} == {planted, decoy}
    assert {m for m in consistent if m & 7} == {planted}
    return N, distances, physical, truth_profile, (str(eta), str(beta)), sorted(consistent)


if __name__ == "__main__":
    inner = Field(0b1011)
    for t in (1, 2):
        code, centers, unions = check_moments(inner, t)
        print(f"t={t}: {len(code)} symbols, {centers} centers, {unions} list-union thresholds")
    code = binary_code(inner, 1)
    for scenario in ("intermittent", "two messages", "incoherent"):
        for record in rs_fixture(inner, code, 2, scenario):
            print("scenario, soft, degree, above threshold, factors, tested messages:", record)
    # Pack two GF(8) coefficients into one six-bit GF(64) symbol.
    for record in rs_fixture(Field(0b1000011), binary_code(inner, 2), 2, "ambiguous"):
        print("scenario, soft, degree, above threshold, factors, tested messages:", record)
    print("Walsh word checks, optimal boundary attained:", walsh_controls())
    print("grouped directions, weighted block moments, (sites, groups, distinct experts):",
          grouped_support_controls())
    print("two-stage prefix calls, all models retained, some retained, empty:",
          prefix_compression_controls())
    print("Walsh majority targets and audited literal-pin updates:", entropy_pinning_controls())
    print("folded Hamming sites, distances, signed surpluses, point scores, dyadics, and roots:",
          folded_hamming_control())
