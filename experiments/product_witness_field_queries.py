"""Product-weight queries to a SAT witness tensor over a binary extension field."""

from fractions import Fraction
from math import comb

from folded_literal_advice import poly_div
from pinned_gate_sign_cnf import zero_pad_rows
from weak_literal_advice import kernel_vector


def matching_hit_probability(counts):
    """Probability that a uniform perfect matching avoids like-color pairs."""
    counts = tuple(counts)
    sites = sum(counts)
    if sites % 2 or any(type(c) is not int or c < 0 for c in counts):
        raise ValueError("expected nonnegative color counts with even sum")
    double_factorials = [1]
    for size in range(2, sites+1, 2):
        double_factorials.append((size-1)*double_factorials[-1])
    coefficients = [1]
    for count in counts:
        local = [comb(count, 2*j)*double_factorials[j] for j in range(count//2+1)]
        combined = [0]*(len(coefficients)+len(local)-1)
        for i, a in enumerate(coefficients):
            for j, b in enumerate(local):
                combined[i+j] += a*b
        coefficients = combined
    pairs = sites//2
    hits = sum((-1)**j*c*double_factorials[pairs-j] for j, c in enumerate(coefficients))
    return Fraction(hits, double_factorials[pairs])


def optimal_matching_hit(sites, field_size):
    if sites < 2 or sites % 2 or field_size < 2 or field_size & (field_size-1):
        raise ValueError("expected positive even size and binary field order")
    colors = min(sites, field_size+1)
    base, extra = divmod(sites, colors)
    return matching_hit_probability([base+1]*extra+[base]*(colors-extra))


def projective_point(index, field):
    if not 0 <= index <= field.q:
        raise ValueError("invalid projective-point index")
    return (0, 1) if index == field.q else (1, index)


def witness_score(field, words, weights):
    """Literal sum over supplied words, used as the finite reference oracle."""
    answer = 0
    for word in words:
        value = 1
        for i, pair in enumerate(weights):
            value = field.table[value][pair[(word >> i) & 1]]
        answer ^= value
    return answer


def matching_formula(matching, reject=False):
    """Connected proper CNF with three fixed-zero pads and an optional contradiction."""
    sites = 2*len(matching)
    if sites == 0 or sorted(v for pair in matching for v in pair) != list(range(sites)):
        raise ValueError("the pairs must partition the named sites")
    pads = tuple(range(sites+1, sites+4))
    rows = zero_pad_rows(pads)
    for left, right in matching:
        a, b = left+1, right+1
        rows.extend(((a, b, pads[0]), (-a, -b, pads[0])))
    rows.append((pads[0] if reject else -pads[0], pads[1], pads[2]))
    return tuple(rows)


def padded_formula(rows, sites, total):
    """Attach a path forbidding adjacent ones and connect each site to fixed-zero pads."""
    if sites < 1 or total < sites+3:
        raise ValueError("allow three new zero pads")
    pads = tuple(range(total-2, total+1))
    free = total-3
    added = zero_pad_rows(pads)
    added.extend((-i, -i-1, pads[0]) for i in range(sites+1, free))
    added.extend((i, -pads[0], pads[1]) for i in range(1, free+1))
    return tuple(rows)+tuple(added)


def padding_score(field, weights):
    """Contract independent sets of the padding path, followed by all three zero pads."""
    if len(weights) < 3:
        raise ValueError("missing zero-pad activities")
    zero, one = 1, 0
    for a, b in weights[:-3]:
        zero, one = field.table[a][zero ^ one], field.table[b][zero]
    value = zero ^ one
    for a, _ in weights[-3:]:
        value = field.table[value][a]
    return value


def decode_constant(field, samples, degree):
    """Recover the constant coefficient within the Reed–Solomon unique-decoding radius."""
    if not 0 <= degree < len(samples) or len({t for t, _ in samples}) != len(samples):
        raise ValueError("need distinct nodes and more samples than the degree")
    errors = (len(samples)-degree-1)//2
    top = degree+errors
    system = []
    for t, y in samples:
        powers = [1]
        for _ in range(top):
            powers.append(field.table[t][powers[-1]])
        system.append(powers+[field.table[y][p] for p in powers[:errors+1]])
    try:
        coefficients = kernel_vector(system, top+errors+2, field)
    except StopIteration:
        return None
    numerator, locator = coefficients[:top+1], coefficients[top+1:]
    if not any(locator):
        return None
    def multiply(a, b):
        return field.table[a][b]
    polynomial, remainder = poly_div(numerator, locator, multiply, field.q)
    if remainder or len(polynomial) > degree+1:
        return None
    if sum(field.evaluate(polynomial, t) != y for t, y in samples) > errors:
        return None
    return polynomial[0] if polynomial else 0


def parity_from_random_scores(field, rows, sites, total, evaluator, rng):
    """Use a uniform-projective average-case score algorithm on an explicitly padded formula."""
    if field.q < 256*(sites+1) or field.q**2 < 256*total:
        raise ValueError("field too small for the stated decoding and padding bounds")
    printed = padded_formula(rows, sites, total)
    return correct_padded_parity(field, printed, sites, total, padding_score, evaluator, rng)


def correct_padded_parity(field, printed, sites, total, denominator_score, evaluator, rng):
    """Apply the shared curve decoder after a caller certifies its padding denominator."""
    linear = [rng.randrange(field.q) for _ in range(sites)]
    quadratic = [rng.randrange(field.q) for _ in range(sites)]
    samples = []
    for t in range(1, 64*(sites+1)+1):
        t2 = field.table[t][t]
        core = [(1, 1 ^ field.table[t][a] ^ field.table[t2][b])
                for a, b in zip(linear, quadratic)]
        extra = [projective_point(rng.randrange(field.q+1), field) for _ in range(total-sites)]
        denominator = denominator_score(field, extra)
        candidate = evaluator(printed, core+extra) if denominator else 0
        value = field.table[candidate][field.power(denominator, field.q-2)] if denominator else 0
        samples.append((t, value))
    answer = decode_constant(field, samples, 2*sites)
    return answer if answer in (0, 1) else None
