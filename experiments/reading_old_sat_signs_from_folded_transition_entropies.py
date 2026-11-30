"""Measure an old site's signed degree from fresh transitions on its two folded arms."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_coherent_sign_reads_before_pivot_choice import log_interval
from check_scope_totals_and_signed_site_counts import read_counts
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from reading_signed_counts_from_punctured_sat_banks import endpoint_weights, occurrence_weighted_numbered_word


@lru_cache(maxsize=4096)
def log2_lower(value, bits=80):
    """A dyadic lower bound with absolute error below 2^-bits on every positive rational."""
    value = F(value)
    if value <= 0 or bits < 1:
        raise ValueError("expected a positive logarithm argument and precision")
    n, d = value.as_integer_ratio()
    exponent = n.bit_length() - d.bit_length()
    mantissa = value / F(2)**exponent
    if mantissa < 1:
        exponent -= 1
        mantissa *= 2
    if mantissa == 1:
        return F(exponent)
    scale = 1 << (bits + 3)
    rounded = F(int(mantissa * scale), scale)
    terms = (bits + 12)//3 + 2
    lower, upper = log_interval(rounded, terms)
    l2, u2 = _ln_two(terms)
    result = exponent + F(int(scale*max(0, lower)/u2), scale)
    # The derivative of log2 on [1,2] is less than two.
    if exponent + upper/l2 + F(2, scale) - result >= F(1, 1 << bits):
        raise ArithmeticError("logarithm enclosure missed its stated precision")
    return result


@lru_cache(maxsize=16)
def _ln_two(terms):
    return log_interval(F(2), terms)


def signed_transition_entropy(law, *, keep_relative_sign=True):
    """Conditional entropy of a randomly oriented named edge to absolute error 2^-80."""
    total = sum(law.values())
    if total <= 0 or any(w <= 0 for w in law.values()):
        raise ValueError("positive signed token masses are required")
    directed = Counter()
    marginal = Counter()
    for (a, b, sign), weight in law.items():
        if sign not in (0, 1):
            raise ValueError("expected a binary relative literal sign")
        for first, other in ((a, b), (b, a)):
            directed[first, other, sign if keep_relative_sign else 0] += weight
            marginal[first] += weight
    return sum(w * log2_lower(F(marginal[a], w)) for (a, _, _), w in directed.items()) / (2*total)


def binary_entropy(p):
    p = F(p)
    if not 0 <= p <= 1:
        raise ValueError("expected a probability")
    return sum(x * log2_lower(1/x) for x in (p, 1-p) if x)


def top_level_entropy(h, noise=F(1, 2**25), mass=F(1, 2**25)):
    """Entropy when the shared row rate is noise with probability mass and zero otherwise."""
    if h <= 0 or not 0 < noise < 1 or not 0 < mass <= 1:
        raise ValueError("invalid optional dimension or noise parameters")
    hit = 1 - (1-noise)**h
    return mass*h*binary_entropy(noise) + binary_entropy(mass*hit) - mass*binary_entropy(hit)


def infer_negative_count(optional_one, optional_zero, short, long):
    """Read the nearest of the six entropy levels and check the independent opposite arm."""
    gap = long - short
    if gap <= 0:
        raise ValueError("entropy calibration levels must increase")
    estimates = (5*(long-optional_one)/gap, 5*(optional_zero-short)/gap)
    integers = [round(x) for x in estimates]
    if integers[0] != integers[1] or not 0 <= integers[0] <= 5:
        raise ValueError("the two arms disagree on a degree-five sign count")
    if any(abs(x-integers[0]) >= F(1, 4) for x in estimates):
        raise ValueError("the measured arms are too far from a calibrated count")
    return integers[0]


def entropy_occurrence_counts(original, laws, relations, union, *, repetitions):
    """Use an acquired oriented bank law, old axes and distinct clauses, with no per-hole search."""
    banks, local = bank_scopes(laws)
    if not local or repetitions < 4:
        raise ValueError("a nonempty repeated domain with at least four copies is required")
    d = 7**repetitions
    if any(len(sites).bit_length() < d for sites, _, _ in local):
        raise ValueError("the complete mask inventory does not fit the measured scopes")
    return counts_at_calibration(original, laws, (banks, local), top_level_entropy(3*(d//7)),
                                 top_level_entropy(4*(d//7)))


def counts_at_calibration(original, laws, bank_data, short, long):
    """Measure both arm entropies and the frequencies of the acquired unsigned scopes."""
    banks, local = bank_data
    holes = defaultdict(dict)
    for clause in original.clauses:
        ordered = sorted(clause, key=abs)
        scope = tuple(map(abs, ordered))
        hole = sum(int(v < 0) << j for j, v in enumerate(ordered))
        holes[scope][hole] = clause
    totals = {}
    negative = {}
    for bank, name in sorted(original.bank_literals.items()):
        v = abs(name)
        if v in negative:
            continue
        arms = tuple(map(frozenset, banks[bank]))
        if arms in laws:
            observed = laws[arms]
        else:
            observed = laws[arms[::-1]][::-1]
        # The active arm has forced opposition at its recovered bit. Its OTHER
        # labels are optional, so old value one is optional on side (name < 0).
        one, zero = (observed[int(name < 0)], observed[int(name > 0)])
        negative[v] = infer_negative_count(signed_transition_entropy(one, keep_relative_sign=False),
                                           signed_transition_entropy(zero, keep_relative_sign=False), short, long)
        weights = endpoint_weights(one)
        incident = [scope for scope in holes if v in scope]
        mass = Counter()
        for (sites, indices, _), axes in zip(local, original.local_axes, strict=True):
            if bank not in indices:
                continue
            present = {abs(n) for _, n in axes}
            containing = [scope for scope in incident if present.issuperset(scope)]
            if len(containing) != 1:
                raise ValueError("the recovered site needs one incident old triple in this right scope")
            mass[containing[0]] += sum(weights.get(x, 0) for x in sites)
        if set(mass) != set(incident) or sum(mass.values()) != 1:
            raise ValueError("unsigned scope masses do not partition the fresh arm")
        integers = {scope: round(5*value) for scope, value in mass.items()}
        if min(integers.values(), default=0) <= 0 or sum(integers.values()) != 5:
            raise ValueError("unsigned scope frequencies do not round to degree five")
        for scope, count in integers.items():
            if totals.setdefault(scope, count) != count:
                raise ValueError("the sites disagree on an unsigned scope total")
    if set(negative) != {v for scope in holes for v in scope} or totals.keys() != holes.keys():
        raise ValueError("some old sites or scopes are missing from the frequency measurements")
    tables = read_counts({scope: (totals[scope], group.keys()) for scope, group in holes.items()}, negative)
    return Counter({holes[scope][hole]: count for scope, table in tables.items() for hole, count in table.items()})


def entropy_weighted_numbered_word(printed, repetitions, old_word=majority_word):
    """Return a fully scored numbered word, retaining the earlier literal fallbacks."""
    return occurrence_weighted_numbered_word(printed, repetitions, old_word, measure_counts=entropy_occurrence_counts)
