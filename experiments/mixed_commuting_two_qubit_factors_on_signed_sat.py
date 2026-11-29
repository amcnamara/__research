"""Choose and derandomize a shared two-qubit response on mixed commuting rows."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

from coupled_two_qubit_tables_for_strict_pauli_lines import layer_tables, pair_bit
from rounding_named_pauli_clause_measurements import multiply, ordinary_loss, symplectic
from rounding_products_of_contextual_pauli_lines import minimize_wrong_corners


KINDS = ('line', 'identity', 'zero-a', 'zero-b', 'zero-c')
DENOM = 8100
MIXED_TABLE = 0xf83c2f832f83f83cf83c07c3d07cd07cd07cf83c2f83f83cc1c93e36c1c9d07c


def kind(triple):
    if triple == (0, 0, 0):
        return 'identity'
    if 0 not in triple:
        return 'line'
    return KINDS[2+triple.index(0)]


@cache
def local_orbits():
    tests = tuple((a, b, a ^ b) for a, b in product(range(16), repeat=2) if not symplectic(a, b, 2))
    types = tuple(map(kind, tests))
    phase = tuple(1-2*(multiply(a, b, 2)//2) for a, b, _ in tests)
    orbits = {t: tuple(i for i, v in enumerate(types) if v == t) for t in KINDS}
    return tests, types, phase, orbits


@cache
def axis_bits():
    """The maximizing axis signs for a strict line opposite a repeated axis."""
    tests, _, signs, orbits = local_orbits()
    axes = []
    for reverse in (False, True):
        slopes = [0]*16
        for i in orbits['line']:
            a, b, c = tests[i]
            for z in range(1, 16):
                bit = pair_bit(z, a) ^ pair_bit(z, b) if reverse else pair_bit(a, z) ^ pair_bit(b, z)
                slopes[c] += signs[i]*(1-2*bit)
        axes.append(tuple(int(s < 0) for s in slopes))
    return tuple(axes)


def mixed_bit(a, b, table='strict'):
    if table == 'mixed':
        return (MIXED_TABLE >> (16*a+b)) & 1
    if table != 'strict':
        raise ValueError("unknown two-factor response")
    if a and b:
        return pair_bit(a, b)
    left, right = axis_bits()
    return left[a] if a else right[b]


@cache
def local_frames():
    tests = local_orbits()[0]
    lookup = {x: i for i, x in enumerate(tests)}
    return [(axes, tuple(lookup[tuple(axes[v][0] for v in x)] for x in tests))
            for axes, _ in layer_tables()[-1]]


@cache
def orbit_scores(response='strict'):
    tests, _, signs, orbits = local_orbits()
    bits = tuple(tuple(mixed_bit(a, b, response) for b in range(16)) for a in range(16))
    pair = tuple(tuple(signs[i]*signs[j]*(1-2*(sum(bits[a][b] for a, b in zip(x, y)) % 2))
                       for j, y in enumerate(tests)) for i, x in enumerate(tests))
    conditional = [{t: sum(scores[j] for j in js)*(90//len(js)) for t, js in orbits.items()}
                   for scores in pair]
    single_mean = {t: sum(signs[i] for i in js)*(DENOM//len(js)) for t, js in orbits.items()}
    pair_mean = {(s, t): sum(conditional[i][t] for i in js)*(90//len(js))
                 for s, js in orbits.items() for t in KINDS}
    return single_mean, pair_mean, conditional, pair, local_frames()


def matchings(indices):
    if not indices:
        yield ()
        return
    i, *rest = indices
    for other in matchings(rest):
        yield ((i,), *other)
    for j in rest:
        for other in matchings([k for k in rest if k != j]):
            yield ((i, j), *other)


def type_price(types, groups):
    singles, pairs, _, _, _ = orbit_scores()
    return prod(F(singles[types[g[0]]] if len(g) == 1 else pairs[types[g[0]], types[g[1]]],
                  DENOM) for g in groups)


def response_choices(groups):
    return product(*(('strict', 'mixed') if len(g) == 2 else ('single',) for g in groups))


def group_mean(group, response, kinds):
    if len(group) == 1:
        return orbit_scores()[0][kinds[group[0]]]
    return orbit_scores(response)[1][kinds[group[0]], kinds[group[1]]]


def mixed_word(clauses, operators):
    """Return the full old word, its literal loss, proven bias, and chosen matching."""
    tests, types, phases, _ = local_orbits()
    frames = orbit_scores()[-1]
    if not operators or not clauses:
        raise ValueError("supply ternary clauses and a signed four-factor table")
    if any(len(digits) != 4 or min(digits) < 0 or max(digits) > 15 or sign not in (0, 1)
           for digits, sign in operators.values()):
        raise ValueError("expected four two-qubit directions and one scalar sign per name")
    lookup = {test: i for i, test in enumerate(tests)}
    rows = []
    hist = Counter()
    for clause in clauses:
        if len(clause) != 3 or len({abs(x) for x in clause}) != 3:
            raise ValueError("the received row must have three distinct names")
        digits = [operators[abs(v)][0] for v in clause]
        if any(not any(d) for d in digits) or digits[0] == digits[1]:
            raise ValueError("the first two global directions must be independent")
        local = tuple(zip(*digits))
        if any(x not in lookup for x in local):
            raise ValueError("local triples must be commuting with zero sum")
        indices = tuple(lookup[x] for x in local)
        polarity = sum(operators[abs(v)][1] + (v < 0) for v in clause)
        if (1-2*(polarity % 2))*prod(phases[i] for i in indices) != -1:
            raise ValueError("the signed physical row must have odd operator product")
        hist[tuple(types[i] for i in indices)] += 1
        rows.append(indices)
    prices = {}
    for groups in matchings(tuple(range(4))):
        for responses in response_choices(groups):
            total = sum(n*prod(group_mean(g, s, t) for g, s in zip(groups, responses))
                        for t, n in hist.items())
            prices[groups, responses] = F(total, len(rows)*DENOM**len(groups))
    groups, responses = max(prices, key=prices.get)
    bias = prices[groups, responses]
    chosen = {}
    factors = [1]*len(rows)
    for h, (group, response) in enumerate(zip(groups, responses)):
        i = group[0]
        weights = []
        for pref, row in zip(factors, rows):
            kinds = tuple(types[t] for t in row)
            future = prod(group_mean(g, t, kinds) for g, t in zip(groups[h+1:], responses[h+1:]))
            weights.append(pref*future)
        if len(group) == 1:
            buckets = Counter()
            for n, row in zip(weights, rows):
                buckets[row[i]] += n
            f = max(frames, key=lambda fr: sum(n*phases[fr[1][t]] for t, n in buckets.items()))
            chosen[i] = f[0]
            factors = [w*phases[f[1][row[i]]] for w, row in zip(factors, rows)]
            continue
        j = group[1]
        _, _, conditional, paired, _ = orbit_scores(response)
        left = Counter()
        for n, row in zip(weights, rows):
            left[row[i], types[row[j]]] += n
        first = max(frames, key=lambda fr: sum(n*conditional[fr[1][x]][t]
                                                for (x, t), n in left.items()))
        second_loads = Counter()
        for n, row in zip(weights, rows):
            second_loads[first[1][row[i]], row[j]] += n
        second = max(frames, key=lambda fr: sum(n*paired[x][fr[1][y]]
                                                 for (x, y), n in second_loads.items()))
        chosen[i], chosen[j] = first[0], second[0]
        factors = [w*paired[first[1][row[i]]][second[1][row[j]]] for w, row in zip(factors, rows)]
    if sum(factors) < len(clauses)*bias:
        raise ArithmeticError("fixing Clifford frames lost the proven bias")
    values = {}
    directions = {}
    for name, (digits, signed) in operators.items():
        images = [chosen[i][v] for i, v in enumerate(digits)]
        paired_bits = sum(mixed_bit(images[g[0]][0], images[g[1]][0], response)
                          for g, response in zip(groups, responses) if len(g) == 2)
        values[name] = (signed + sum(s for _, s in images) + paired_bits) % 2
        directions[name] = sum(v << (4*i) for i, v in enumerate(digits))
    word = minimize_wrong_corners(clauses, values, directions)
    actual = ordinary_loss(clauses, word)
    if 8*actual > (1-bias)*len(clauses):
        raise ArithmeticError("the literal output missed its orbit-price certificate")
    return word, actual, bias, tuple(zip(groups, responses))


def two_population_game():
    line = F(3, 5)
    paired = F(343, 675)
    axis = F(1, 25)
    strict = (line**4, paired*line**2, paired**2)
    one_missing = (line**3, (paired*line + axis*line**2)/2, axis*paired)
    mass = (one_missing[0]-one_missing[1])/(one_missing[0]-one_missing[1]+strict[1]-strict[0])
    pair_mass = (one_missing[0]-strict[0])/(one_missing[0]-strict[0]+strict[1]-one_missing[1])
    return strict, one_missing, mass, pair_mass, mass*strict[0]+(1-mass)*one_missing[0]


def free_pivot_prices():
    """Two complete orbit biases with arbitrary response at each pivot direction."""
    a, u, t = F(3, 5), F(343, 675), F(7, 15)
    c, d = F(1, 25), F(41, 75)
    return {
        'singles': (a**4, a**3),
        'U': (u*a*a, (u*a+c*a*a)/2),
        'T': (t*a*a, (t*a+d*a*a)/2),
        'UU': (u*u, u*c),
        'UT': (u*t, (c*t+d*u)/2),
        'TT': (t*t, t*d),
    }
