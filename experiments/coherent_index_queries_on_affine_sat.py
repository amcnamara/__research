"""Optimal coherent indexed sign queries for the connected ternary XOR clause verifier."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, lcm, sqrt
from random import Random

from check_affine_xor_path_evidence import direct_loss
from compressing_native_right_extension_messages import reduce_equations
from heralded_parity_queries import volume, walsh
from interference_under_a_left_syndrome_budget import krawtchouk
from signed_pair_summaries_on_affine_sat import clauses_for, cyclic_scopes


def gram_pencils(g, queries, radius):
    """Integer Gram and diagonal metric on every spin sector, with the shorter cutoff as columns."""
    columns, rows = sorted((queries, radius))
    for j in range(min(columns, g//2)+1):
        n = g-2*j
        width = min(n, columns-j)+1
        height = min(n, rows-j)+1
        weights = [comb(n, k) for k in range(height)]
        polynomials = [[krawtchouk(n, i, k) for k in range(height)] for i in range(width)]
        gram = [[sum(w*x*y for w, x, y in zip(weights, left, right)) for right in polynomials]
                for left in polynomials]
        yield gram, [(1 << n)*comb(n, i) for i in range(width)]


def below_threshold(gram, metric, threshold):
    """Test strict positive definiteness of threshold*metric - gram by integer elimination."""
    den = threshold.denominator
    a = [[-x*den for x in row] for row in gram]
    for i, scale in enumerate(metric):
        a[i][i] += threshold.numerator*scale
    previous = 1
    for i in range(len(a)):
        pivot = a[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1, len(a)):
            for k in range(j, len(a)):
                a[k][j] = a[j][k] = (pivot*a[j][k]-a[j][i]*a[i][k])//previous
        previous = pivot
    return True


def optimum_interval(g, queries, radius, bits=24):
    """A certified dyadic enclosure of the finite worst-signing optimum."""
    if min(g, queries, radius, bits) < 0 or max(queries, radius) > g:
        raise ValueError("queries and radius must be integers from zero to the number of charges")
    if queries+radius >= g:
        return F(1), F(1)
    if min(queries, radius) == 0:
        exact = F(volume(g, max(queries, radius)), 1 << g)
        return exact, exact
    pencils = list(gram_pencils(g, queries, radius))
    low, high = F(0), F(1)
    for _ in range(bits):
        mid = (low+high)/2
        if all(below_threshold(gram, metric, mid) for gram, metric in pencils):
            high = mid
        else:
            low = mid
    return low, high


def individual_phase(subset, signing, queries, g):
    """Classically track each query on the |-> or the invariant |+> target eigenstate."""
    active = [i for i in range(g) if subset >> i & 1]
    if len(active) > queries:
        raise ValueError("the character exceeds the access budget")
    sign = 1
    for step in range(queries):
        if step < len(active) and signing >> active[step] & 1:
            sign *= -1
    return sign


def lift(scopes, predicted):
    system = [(sum(1 << (v-1) for v in scope), (predicted >> i) & 1)
              for i, scope in enumerate(scopes)]
    reduced = reduce_equations(system)
    if reduced is None:
        raise ValueError("incompatible charge prediction")
    return sum(rhs << (mask.bit_length()-1) for mask, rhs in reduced)


def spectral_controls():
    checks = 0
    for g in range(1, 7):
        for q in range(g+1):
            for d in range(g+1):
                lo, hi = optimum_interval(g, q, d, 12)
                if q+d < g:
                    columns = [w for w in range(1 << g) if w.bit_count() <= min(q, d)]
                    hats = walsh([int(x.bit_count() <= max(q, d)) for x in range(1 << g)])
                    raw = [[hats[a^b] for b in columns] for a in columns]
                    metric = [1 << g]*len(columns)
                    assert not below_threshold(raw, metric, lo)
                    assert below_threshold(raw, metric, hi+F(1, 2**24))
                else:
                    assert lo == hi == 1
                checks += 1
    return checks


def clause_and_oracle_controls(rng):
    cases = oracle_calls = 0
    for g in (4, 5):
        scopes = cyclic_scopes(g)
        words = [lift(scopes, y) for y in range(1 << g)]
        for q in range(g+1):
            frequencies = [rng.randrange(-9, 10) if s.bit_count() <= q else 0 for s in range(1 << g)]
            frequencies[0] = max(1, frequencies[0])
            norm = (1 << g)*sum(a*a for a in frequencies)
            canonical = walsh(frequencies)
            for true in range(1 << g):
                chars = []
                for s, a in enumerate(frequencies):
                    chars.append(a*individual_phase(s, true, q, g) if a else 0)
                    oracle_calls += q if a else 0
                amplitudes = walsh(chars)
                clauses = clauses_for(scopes, true)
                for y, val in enumerate(amplitudes):
                    assignment = {v+1: words[y] >> v & 1 for v in range(g)}
                    assert direct_loss(clauses, assignment) == (y^true).bit_count()
                    assert val == canonical[y^true]
                    cases += 1
                total = sum(val*val for val in amplitudes)
                assert total == norm
            d = (g+3)//4-1
            _, hi = optimum_interval(g, q, d)
            assert sum(v*v for w, v in enumerate(canonical) if w.bit_count() <= d) <= hi*norm
    return cases, oracle_calls


def adaptive_circuit_controls(rng):
    """Interleave the actual indexed bit flip with sign permutations and register Hadamards."""
    circuits = degree_checks = estimates = 0
    for g, q in product((3, 4, 5), range(4)):
        dim = 1 << ((g-1).bit_length()+2)
        size = 1 << g
        for _ in range(3):
            layers = [(rng.sample(range(dim), dim), [rng.choice((-1, 1)) for _ in range(dim)],
                       1 << rng.randrange(dim.bit_length()-1)) for _ in range(q+1)]
            outcomes = []
            for true in range(size):
                state = [1]+[0]*(dim-1)
                for step, (perm, signs, bit) in enumerate(layers):
                    state = [signs[j]*state[i] for j, i in enumerate(perm)]
                    for j in range(dim):
                        if not j & bit:
                            a, b = state[j], state[j|bit]
                            state[j], state[j|bit] = a+b, a-b
                    if step < q:
                        state = [state[j ^ ((true >> ((j//2) % g)) & 1)] for j in range(dim)]
                assert sum(x*x for x in state) == 1 << (q+1)
                outcomes.append(state)
            d = (g+3)//4-1
            best_average = 0
            for column in zip(*outcomes):
                spectrum = walsh(column)
                assert all(not x or s.bit_count() <= q for s, x in enumerate(spectrum))
                degree_checks += len(spectrum)
                best_average += max(sum(x*x for true, x in enumerate(column) if (true^y).bit_count() <= d)
                                    for y in range(size))
                estimates += size
            _, upper = optimum_interval(g, q, d, 16)
            assert F(best_average, size*(1 << (q+1))) <= upper
            circuits += 1
    return circuits, degree_checks, estimates


def tilt_squared_upper(a, b, bits=72):
    trace = (1+a*a)*(1+b*b)/2
    discriminant = trace**2-4*a*a*b*b
    scaled = discriminant * (1 << (2*bits))
    root = isqrt(scaled.numerator//scaled.denominator)
    return (trace + F(root+1, 1 << bits))/2


def rate_certificates():
    examples = [(F(1, 4), F(1, 16), F(222, 256), F(199, 256), F(999, 1000)),
                (F(1, 2048), F(15, 32), F(107, 256), F(245, 256), F(1999, 2000))]
    for delta, alpha, a, b, base in examples:
        power = lcm(delta.denominator, alpha.denominator)
        upper = tilt_squared_upper(a, b)
        assert upper**power < base**power*a**int(2*delta*power)*b**int(2*alpha*power)
    return len(examples)


def rounded_threshold_controls():
    # A rational product input with Fourier error 1/10 has inclusion probability 1/5.
    # On n surviving bits, both probabilities and both median surpluses are exact rationals.
    alpha, delta = F(1, 5), F(1, 10)
    assert 4*alpha*(1-alpha) == (1-2*delta)**2
    reserved = 30
    cases = 0
    for g in (90, 127, 191, 256):
        n = g-reserved
        q = int(alpha*g)
        d = (g+9)//10-1
        def cdf(p, k):
            return sum(comb(n, i)*p**i*(1-p)**(n-i) for i in range(k+1))
        frequency, output = cdf(alpha, q), cdf(delta, d)
        assert frequency > F(1, 2) and output > F(1, 2)
        # A rigorous lower bound from the difference of squared norms.
        assert (frequency+output-1)**2/4 > F(1, 10*n)
        cases += 1
    return cases


def singular_slab_controls():
    # The matrix sqrt(2) D_a H D_b maps (27,14) to 3(13,4).
    # Its transpose maps (13,4) to 3(27,14)/5. The squared singular value of D_a H D_b is 9/10.
    a, b = F(4, 5), F(6, 7)
    assert (27+14*b, a*(27-14*b)) == (39, 12)
    assert (13+4*a, b*(13-4*a)) == (F(81, 5), F(42, 5))
    successes = []
    for n in (8, 12, 36, 100, 196):
        width = 2*(isqrt(n)+1)
        input_weights = [k for k in range(n+1) if abs(k-F(196*n, 925)) <= width]
        output_weights = [k for k in range(n+1) if abs(k-F(16*n, 185)) <= width]
        total = F(0)
        for k in output_weights:
            raw = sum(27**(n-l)*12**l*krawtchouk(n, l, k) for l in input_weights)
            total += comb(n, k)*13**(n-k)*(4*a)**k*raw
        proportion = total / 555**n
        assert F(1, 2) <= proportion <= 1
        if n <= 12:
            vector = [27**(n-w.bit_count())*12**w.bit_count() if w.bit_count() in input_weights else 0
                      for w in range(1 << n)]
            expanded = walsh(vector)
            assert total == sum(val*13**(n-w.bit_count())*(4*a)**w.bit_count()
                                for w, val in enumerate(expanded) if w.bit_count() in output_weights)
        successes.append(float(proportion))
    return successes


def completion_controls():
    """Exact whole-sign recovery, arbitrary-mask control, and domination after a conditional completion."""
    g = 4
    size = 1 << g
    marginals = []
    for true in range(size):
        weights = [F(1+(true & y).bit_count(), 5**(true^y).bit_count()) for y in range(size)]
        marginals.append([w/sum(weights) for w in weights])
        arbitrary = walsh([(-1)**((mask & true).bit_count() % 2) for mask in range(size)])
        assert arbitrary == [size*int(y == true) for y in range(size)]
    cases = 0
    for q in range(g+1):
        uniform_ball = [int(s.bit_count() <= q) for s in range(size)]
        errors = [F(v*v, size*sum(uniform_ball)) for v in walsh(uniform_ball)]
        assert errors[0] == optimum_interval(g, q, 0)[0]
        for true in range(size):
            target = marginals[true]
            proposal = [sum(errors[true^guess]*marginals[guess][y] for guess in range(size))
                        for y in range(size)]
            old = full = F(0)
            for y, (p, source) in enumerate(zip(target, proposal)):
                old += p*p/source
                k = F(1+(true^y).bit_count(), g+2)
                full += sum((p*w)**2/(source*w) for w in (k, 1-k))
            assert 1 <= full == old <= 1/errors[0]
            cases += 1
    return cases


if __name__ == "__main__":
    rng = Random(408177)
    print("full-cube versus spin optima", spectral_controls(), flush=True)
    print("literal readouts, indexed character calls", clause_and_oracle_controls(rng), flush=True)
    print("adaptive circuits, Fourier coefficients, decoded estimates", adaptive_circuit_controls(rng), flush=True)
    print("exact tilt bounds, rounded critical controls", rate_certificates(), rounded_threshold_controls(), flush=True)
    print("retained tilted tensor overlaps", singular_slab_controls(), flush=True)
    print("full-moment completion controls", completion_controls(), flush=True)
    for g, d, queries in ((128, 31, (0, 4, 8, 9, 16)), (4096, 1, (1920, 1957))):
        for q in queries:
            lo, hi = optimum_interval(g, q, d, 28)
            print(f"g={g} q={q} d={d}  [{float(lo):.10g}, {float(hi):.10g}]", flush=True)
    print("native and thermal transition", *(0.5-sqrt(p*(1-p)) for p in (1/4, 1/2048)))
