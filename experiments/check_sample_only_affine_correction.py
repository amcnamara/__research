"""Independent rational checks for the sample-only affine uniformizer.

The reference uses ordinary XOR convolution of integer tables. The other
calculation works directly with the observable witness and character tests,
the fixed-gain sign factory, and both thinning probabilities.
"""

from collections import Counter
from fractions import Fraction as F
from math import ceil


def xor_product(left, right):
    out = [0]*len(left)
    for x, a in enumerate(left):
        for y, b in enumerate(right):
            out[x ^ y] += a*b
    return out


def xor_power(weights, t):
    result = [1] + [0]*(len(weights)-1)
    base = weights
    while t:
        if t & 1:
            result = xor_product(result, base)
        t //= 2
        if t:
            base = xor_product(base, base)
    return result


def thin_seen(seen, target):
    """Success prerequisite followed by a geometric reciprocal coin."""
    if seen == 0:
        return F(0)  # the reciprocal call cannot be reached
    amplified_miss = (1-seen)/(1-target)
    assert 0 <= amplified_miss < 1
    # L has law target*(1-target)^l. All L amplified miss coins must succeed.
    conditional = target/(1-(1-target)*amplified_miss)
    assert seen*conditional == target
    return seen*conditional


def trials():
    # Each entry lists an affine origin, independent columns and guide masses
    # in coefficient-word order. Different valid origins also enter the audit.
    return (
        (1, 1, (), (1,)),
        (2, 3, (3,), (7, 1)),
        (3, 2, (5,), (1, 5)),
        (3, 1, (3, 6), (1, 1, 1, 1)),
        (4, 9, (3, 6), (2, 3, 5, 7)),
        (3, 5, (3, 5, 4), (1, 2, 1, 3, 2, 1, 3, 1)),
        (3, 1, (3, 6), (1, 3, 2, 0)),  # a legal hull atom never emitted
    )


def span(columns):
    words = [0]
    for column in columns:
        words += [w ^ column for w in words]
    return words


def exact_span_licenses(weights, anchor, draws):
    """Enumerate random linear spans, with integer weights for all sample paths."""
    laws = {frozenset({0}): 1}
    rows = [(x ^ anchor, mass) for x, mass in enumerate(weights) if mass]
    for _ in range(draws):
        new = Counter()
        for subspace, count in laws.items():
            for vector, mass in rows:
                extended = subspace if vector in subspace else subspace.union(x ^ vector for x in subspace)
                new[extended] += count*mass
        laws = new
    normalizer = sum(weights)**draws
    assert sum(laws.values()) == normalizer
    return [F(sum(mass for subspace, mass in laws.items() if (x ^ anchor) in subspace), normalizer)
            for x in range(len(weights))]


def audit_fixture(n, offset, columns, masses):
    volume = 1 << n
    support = tuple(offset ^ x for x in span(columns))
    size = len(support)
    weights = [0]*volume
    for word, mass in zip(support, masses, strict=True):
        weights[word] = mass
    guide = [F(x, sum(weights)) for x in weights]
    moment = sum(1/(size**2 * guide[x]) for x in support) if min(masses) else None
    if moment is not None:
        bound = ceil(moment)
    else:
        half = [sum(guide[x] for x in support if (x & chi).bit_count() % 2)
                for chi in range(volume)]
        bound = ceil(max(1/(4*min(p, 1-p)) for p in half if 0 < p < 1))
    e = 10*n+10
    eta = F(1, 1 << e)
    u = 12*bound+1
    r = (e+n+3) | 1
    t = u*r
    coefficient = (1-eta)/(eta*(1 << r))
    assert coefficient <= F(1,8)
    counts = Counter()
    reference = xor_power(weights, t)
    denom = sum(weights)**t
    assert sum(reference) == denom
    proposal = [F(value,denom) for value in reference]

    # The point-appearance certificate, using the actual test budget.
    draws = 4*bound*volume**2
    for p in guide:
        seen = 1-(1-p)**draws
        if moment is not None:
            assert p == 0 or seen >= F(15,16)
            assert thin_seen(seen, F(1,2)) == (F(1,2) if p else 0)
            counts["point licenses"] += 1

    for anchor in support:
        span_seen = exact_span_licenses(weights, anchor, 4*bound*(n+4))
        assert all((seen >= F(15,16)) if x in support else (seen == 0)
                   for x, seen in enumerate(span_seen))
        licenses = [thin_seen(seen, F(1,2)) for seen in span_seen]
        counts["span licenses"] += volume
        # Each ambient character is sampled once here, including every
        # ambient representative of the character trivial on the hidden span.
        triggered_signs = []
        trivial_count = 0
        full_span_miss_union = F(0)
        for chi in range(volume):
            def sign(x):
                return (-1)**((chi & (x ^ anchor)).bit_count() % 2)

            c = sum(guide[x]*sign(x) for x in support)
            nontrivial = any(sign(x) < 0 for x in support)
            plus = (1+c)/2
            seen = 1-plus**u
            trigger = thin_seen(seen, F(3,4))
            if not nontrivial:
                assert trigger == 0 and c == 1
                trivial_count += 1
                triggered_signs.append((trigger, F(0)))
                continue
            if moment is not None:
                assert 4*plus*(1-plus) >= 1/moment
            assert min(plus, 1-plus) >= F(1,4*bound)
            assert seen >= F(15,16)
            # Random-span license misses with probability at most the sum
            # of the one-sided halfspace miss probabilities. Count distinct
            # restrictions: each appears volume/size times in the ambient sum.
            full_span_miss_union += F(size, volume)*plus**(4*bound*(n+4))
            # Fixed-gain marked factory. On agreeing pairs, the product of
            # first signs has conditional mean (c/agree)^u. Off the amplified
            # event use a fair sign. This also tests c=0 and negative c.
            agree = plus**2+(1-plus)**2
            marked_mass = agree**u
            assert 2*marked_mass <= F(1,2)
            signed_block = 2*marked_mass*(c/agree)**u
            assert signed_block == 2*c**u
            # Independent fair-side race used by the executable sampler.
            # A guessed sign survives with one minus 4/3 its mismatch rate.
            survive_plus = 1-F(4,3)*(1-c**u)/2
            survive_minus = 1-F(4,3)*(1+c**u)/2
            assert min(survive_plus, survive_minus) >= F(1,6)
            assert (survive_plus-survive_minus)/(survive_plus+survive_minus) == signed_block
            triggered_signs.append((trigger, signed_block**r))
            counts["nontrivial character blocks"] += 1
        assert trivial_count*size == volume
        assert full_span_miss_union < F(1,16)
        # Test the entire sampler including a uniform raw proposal, support
        # gate, acceptance rerandomization and global rare/common mixture.
        rare = []
        for x in range(volume):
            if not licenses[x]:
                rare.append(F(0))
                assert proposal[x] == 0
                continue
            mean = F(0)
            for chi, (trigger, power) in enumerate(triggered_signs):
                phase = (-1)**((chi & (x ^ anchor)).bit_count() % 2)
                informed = -F(1,3)-F(4,3)*coefficient*phase*power
                assert -1 <= informed <= 1
                mean += (1-trigger) + trigger*informed
            mean /= volume
            exact = (F(1,size)-(1-eta)*proposal[x])/eta
            assert mean == exact and mean >= F(7,8*size)
            negative = (1-mean)/2
            assert 2*negative <= 1-F(1,2*volume)
            rare.append(licenses[x]*(1-2*negative)/volume)
            counts["accepted support atoms"] += 1
            counts["missing guide atoms corrected"] += (guide[x] == 0)
        assert sum(rare) == F(1,2*volume)
        for x in range(volume):
            final = (1-eta)*proposal[x] + eta*rare[x]*2*volume
            assert final == (F(1,size) if x in support else 0)
            counts["complete-law atoms"] += 1
    return counts


if __name__ == "__main__":
    totals = Counter()
    for fixture in trials():
        totals.update(audit_fixture(*fixture))
    for name, count in totals.items():
        print(f"{name}: {count}")
