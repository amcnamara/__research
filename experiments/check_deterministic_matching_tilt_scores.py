"""Literal, formal-series, cumulant-tree and affine controls for fractional matching scores."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from deterministic_matching_tilt_scores import MatchingTiltScores, TiltedSeries, exponential
from fractional_matching_orientations import PhysicalTiltedMatching


def enclose(interval, truth, epsilon):
    low, high = interval
    assert 0 <= low <= high and low <= truth[1] and truth[0] <= high
    assert high <= (1+epsilon)*low


def unit_root(x, n):
    """Independent absolute rational root enclosure on [0,1]."""
    assert 0 <= x <= 1
    if x in (0, 1):
        return x, x
    a, b = F(0), F(1)
    for _ in range(112):
        c = (a+b)/2
        if c**n < x:
            a = c
        else:
            b = c
    return a, b


def convolve(x, y):
    return [sum((x[j]*y[i-j] for j in range(i+1)), F(0)) for i in range(len(x))]


def direct_series(coeff, logarithm=False):
    # Explicit powers of Z-1 and binomial or log coefficients.
    degree = len(coeff)-1
    delta = [F(0), *coeff[1:]]
    power = [F(1)]+[F(0)]*degree
    result = [F(0)]*(degree+1) if logarithm else power.copy()
    choose = F(1)
    for n in range(1, degree+1):
        power = convolve(power, delta)
        choose *= (F(2, 3)-n+1)/n
        factor = F((-1)**(n+1), n) if logarithm else choose
        result = [a+factor*b for a, b in zip(result, power)]
    return result


def sign_series():
    # Two physically disconnected edges share orientation zero. The last site sees no signs.
    ports = tuple(map(frozenset, ((1,), (0,), (3,), (2,), ())))
    scopes = tuple(map(frozenset, ((0, 1), (1,), (0, 2), (2, 3), ())))
    rates = [F(i+1, 16384) for i in range(5)]
    def activity(c, word):
        scope = {i for v in c for i in scopes[v]}
        projection = sum(1 << i for i in scope) & word
        factor = 1+(projection.bit_count()**2+projection+sum(c)) % 7
        return prod(rates[v] for v in c)*F(factor, 8)
    host = TiltedSeries(ports, scopes, rates, activity)
    assert 2 in host.joined[0] and 2 not in ports[0]
    degree = 7
    @cache
    def native(word):
        polynomial = [F(0)]*(degree+1)
        for mask in range(32):
            weight = F(1)
            for nodes in ((0, 1), (2, 3), (4,)):
                c = frozenset(v for v in nodes if mask >> v & 1)
                if c:
                    weight *= activity(c, word)
            polynomial[mask.bit_count()] += weight
        return polynomial
    powers = [direct_series(native(w)) for w in range(16)]
    comparisons = windows = vanishing = 0
    for values in product((-1, 0, 1), repeat=4):
        pins = {i: bit for i, bit in enumerate(values) if bit >= 0}
        allowed = [w for w in range(16) if all((w >> i) & 1 == bit for i, bit in pins.items())]
        average = [sum(powers[w][n] for w in allowed)/len(allowed) for n in range(degree+1)]
        assert host.coefficients(degree, pins) == direct_series(average, logarithm=True)
        comparisons += degree+1
        if values[:2] == (-1, -1) or len(pins) == 4:
            # All native polynomials at t=1 are between 1 and 2.
            bounds = [unit_root((sum(native(w))/2)**2, 3) for w in allowed]
            scale = unit_root(F(1, 4), 3)
            reference = (sum(z[0] for z in bounds)/(scale[1]*len(bounds)),
                         sum(z[1] for z in bounds)/(scale[0]*len(bounds)))
            tolerance = F(1, 100)
            enclose(host.interval(tolerance, pins), reference, tolerance)
            windows += 1
    for mask in range(1, 16):
        order = (mask.bit_count()+1)//2
        for j in range(order):
            assert not sum((-1)**((mask & w).bit_count())*powers[w][j] for w in range(16))
            vanishing += 1
    return comparisons, windows, vanishing


def partitions(items):
    if not items:
        yield ()
        return
    for parts in partitions(items[1:]):
        yield ((items[0],), *parts)
        for j in range(len(parts)):
            yield (*parts[:j], (items[0], *parts[j]), *parts[j+1:])


def cumulants():
    rng = Random(732948)
    seen = disconnected = nonzero = 0
    for n in range(1, 6):
        splits = tuple(partitions(tuple(range(n))))
        for trial in range(110):
            scopes = [rng.randrange(16) for _ in range(n)]
            if trial % 4 == 0 and n >= 2:
                scopes = [s & 3 for s in scopes[:-1]]+[12]
            labels = [{w & s: rng.randrange(-2, 3) for w in range(16)} for s in scopes]
            @cache
            def moment(part):
                return F(sum(prod(labels[i][w & scopes[i]] for i in part) for w in range(16)), 16)
            value = sum((-1)**(len(part)-1)*factorial(len(part)-1)*prod(moment(p) for p in part)
                        for part in splits)
            edges = [(i, j) for i, j in combinations(range(n), 2) if scopes[i] & scopes[j]]
            trees = 0
            for subset in combinations(edges, n-1):
                reached = {0}
                for _ in range(n-1):
                    for i, j in subset:
                        if i in reached or j in reached:
                            reached.update((i, j))
                trees += len(reached) == n
            assert abs(value) <= 2**(n-1)*trees*prod(max(map(abs, tab.values())) for tab in labels)
            disconnected += trees == 0
            nonzero += value != 0 and n >= 2
            seen += 1
    assert disconnected > 90 and nonzero > 80
    return seen, disconnected, nonzero


def exponential_controls():
    checked = 0
    with localcontext() as ctx:
        ctx.prec = 80
        for numerator, denominator, eps in product(range(-15, 16), (1, 7), (10, 1000)):
            x = F(numerator, denominator)
            low, high = exponential(x, F(1, eps))
            val = (Decimal(numerator)/denominator).exp()
            assert Decimal(low.numerator)/Decimal(low.denominator) <= val
            assert val <= Decimal(high.numerator)/Decimal(high.denominator)
            assert high <= (1+F(1, eps))*low
            checked += 1
    return checked


def long_hashes():
    model = MatchingTiltScores.__new__(MatchingTiltScores)
    model.width, model.phase_error, model.original_bounds = 403, F(0), True
    biases = [F((-1)**i, 101+i%5) for i in range(model.width)]
    visits = []
    def pinned(pins, error):
        visits.append(len(pins))
        mass = prod((1+(-1)**v*biases[i])/2 for i, v in pins.items())
        return F(mass), F(mass)
    model.scaled_sum = pinned
    masks = [3, 6, ((1 << 201)-1) << 4, ((1 << 198)-1) << 205]
    count = terms = 0
    for rank in range(1, 5):
        for rhs in product((0, 1), repeat=rank):
            moments = []
            for dual in range(1 << rank):
                mask = sign = 0
                for j in range(rank):
                    if dual >> j & 1:
                        mask ^= masks[j]
                        sign ^= rhs[j]
                moments.append((-1)**sign*prod(b for i, b in enumerate(biases) if mask >> i & 1))
                terms += mask.bit_count() >= 100
            truth = sum(moments)/F(1 << rank)
            eps = F(1, 32)
            enclose(model.affine_bin(tuple(zip(masks, rhs)), eps), (truth, truth), eps)
            count += 1
    assert max(visits) == 2 and terms > 100
    return count, terms, len(visits)


def physical_checks():
    body, rows = physical_fixture()
    pairs = (((0, 1), (2, 3)), ((1, 2), (3, 4)))
    physical = PhysicalTiltedMatching(body, pairs, 2)
    native = literal_masses(body, rows)
    masses = [native[u | ((3 ^ u) << 2)] for u in range(4)]
    # This reduced-strength fixture uses its literal transfer for the exhaustive count call.
    physical.exact_mass = masses.__getitem__
    scores = MatchingTiltScores(physical)
    assert not scores.original_bounds and len(set(masses)) == 4
    whole = scores.series()
    chosen = [next(v for v, scope in enumerate(whole.reads) if v and scope == pattern)
              for pattern in ({0}, {0, 1}, {1})]
    native_stages = [physical.individual(u, u) for u in range(4)]
    touches = 0
    for v in chosen:
        scope = sum(1 << i for i in whole.reads[v])
        subhost = TiltedSeries([frozenset()], [whole.reads[v]], [whole.rates[v]],
                               lambda c, u: whole.activity(frozenset([v]), u))
        weights = [native_stages[u].activity(1, frozenset([v])) for u in range(4)]
        assert all(value == whole.activity(frozenset([v]), u & scope) for u, value in enumerate(weights))
        assert all(0 < value <= whole.rates[v] for value in weights)
        for pins in ({}, {0: 1}, {1: 0}):
            words = [u for u in range(4) if all((u >> i) & 1 == b for i, b in pins.items())]
            powers = [direct_series([F(1), weights[u], F(0), F(0)]) for u in words]
            expected = direct_series([sum(row[j] for row in powers)/len(words) for j in range(4)], True)
            assert subhost.coefficients(3, pins) == expected
            touches += 4
    eps = F(1, 8)
    roots = [unit_root(F(w, max(masses))**2, 3) for w in masses]
    total = tuple(sum(w[j] for w in roots) for j in range(2))
    def event(words):
        words = tuple(words)
        return (sum(roots[w][0] for w in words)/total[1],
                sum(roots[w][1] for w in words)/total[0])
    for bits in product((-1, 0, 1), repeat=2):
        pins = {i: bit for i, bit in enumerate(bits) if bit >= 0}
        words = [w for w in range(4) if all((w >> i) & 1 == bit for i, bit in pins.items())]
        enclose(scores.pin_probability(pins, eps), event(words), eps)
    count = 0
    for a, b, s, t in product(range(4), range(4), (0, 1), (0, 1)):
        words = [w for w in range(4) if (w & a).bit_count() % 2 == s and (w & b).bit_count() % 2 == t]
        enclose(scores.affine_bin(((a, s), (b, t)), eps), event(words), eps)
        count += 1
    ref_cost = tuple(t**3*F(max(masses), sum(masses))**2 for t in total)
    enclose(scores.optimal_cost(eps), ref_cost, eps)
    rng, atoms = Random(75281), 0
    for mask in (0, 1):
        bins = [0] if mask == 0 else [0, 1]
        draw = physical.prepare_sampler(bin_of=lambda u: (mask & u).bit_count() % 2, relative_error=F(1, 4))
        bits, colors = draw(rng)
        work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
        z = [work[2*i][0] ^ work[2*i+1][0] for i in range(4)]
        left, right = z[0]+2*z[1], 3 ^ (z[2]+2*z[3])
        parents, completion = tuple(bits[v] for v in body.parent_ids), ((bits[6],), work, colors)
        micro = F(literal_weight(rows, body.stage.base, bits, colors), native[left | ((3 ^ right) << 2)])
        ql, qr = event([left]), event([right])
        bin_masses = [event([w for w in range(4) if (w & mask).bit_count() % 2 == b]) for b in bins]
        ba, bb = bin_masses[(left & mask).bit_count() % 2]
        for optimal in (False, True):
            bins_lo, bins_hi = ba, bb
            if optimal:
                norm_lo = sum(v[0]*unit_root(min(F(1), v[0]), 2)[0] for v in bin_masses)
                norm_hi = sum(v[1]*unit_root(min(F(1), v[1]), 2)[1] for v in bin_masses)
                bins_lo = norm_lo*unit_root(min(F(1), ba), 2)[0]
                bins_hi = norm_hi*unit_root(min(F(1), bb), 2)[1]
            reference = micro*ql[0]*qr[0]/bins_hi, micro*ql[1]*qr[1]/bins_lo
            enclose(scores.cut_atom([mask], left, right, parents, completion, eps, optimal), reference, eps)
            atoms += 1
        if mask:
            assert scores.cut_atom([mask], left, right ^ 1, parents, completion, eps) == (0, 0)
    return len(masses), touches, 9, count, atoms


if __name__ == "__main__":
    print("Exact cumulants, disconnected cases and nonzero higher cumulants", cumulants(), flush=True)
    print("Rational exponential enclosures", exponential_controls(), flush=True)
    print("Connected coefficients, fractional normalizers and Fourier cancellations", sign_series(), flush=True)
    print("Affine masses, long dual terms and short pin calls", long_hashes(), flush=True)
    print("Literal orientations, spacer coefficients, pin events, affine systems and full atoms", physical_checks(), flush=True)
