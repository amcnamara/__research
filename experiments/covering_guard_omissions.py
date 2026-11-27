"""Finite trace-family covers and raw restoration with immovable guard pins."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

from hamming_ball_masks import multiply


def trace_character(field_bits, modulus):
    q = 1 << field_bits

    def absolute_trace(x):
        acc = 0
        for _ in range(field_bits):
            acc ^= x
            x = multiply(x, x, q, modulus)
        assert acc in (0, 1)
        return acc

    trace_mask = sum(absolute_trace(1 << i) << i for i in range(field_bits))
    assert trace_mask
    return lambda x: (trace_mask & x).bit_count() % 2


def trace_family(m, field_bits, modulus):
    q = 1 << field_bits
    tr = trace_character(field_bits, modulus)
    # The primitive-element check supplies an independent field-order control.
    seen = set()
    x = 1
    while x not in seen:
        seen.add(x)
        x = multiply(x, 2, q, modulus)
    assert x == 1 and len(seen) == q-1

    # For each coefficient c, tabulate a -> Tr(a c) as a binary linear form.
    trace_forms = [sum(tr(multiply(1 << i, c, q, modulus)) << i for i in range(field_bits))
                   for c in range(q)]
    hist = [0] * (1 << m)
    for b in range(q):
        forms, power = [], 1
        for _ in range(m):
            forms.append(trace_forms[power])
            power = multiply(power, b, q, modulus)
        # Enumerate all q values of a via the images of its field basis bits.
        images = [sum(((c >> i) & 1) << j for j, c in enumerate(forms)) for i in range(field_bits)]
        words = [0]
        for u in images:
            words += [w ^ u for w in words]
        for w in words:
            hist[w] += 1
    assert sum(hist) == q*q
    return hist


def walsh(hist):
    coeff = hist.copy()
    stride = 1
    while stride < len(coeff):
        for first in range(0, len(coeff), 2*stride):
            for i in range(first, first+stride):
                a, b = coeff[i], coeff[i+stride]
                coeff[i], coeff[i+stride] = a+b, a-b
        stride *= 2
    return coeff


def all_subsets(n, size):
    return [sum(1 << i for i in indices) for indices in combinations(range(n), size)]


def weight(mask, weights):
    return sum(w for i, w in enumerate(weights) if mask >> i & 1)


def cover_control():
    weights = (2, 3, 1, 3, 2, 1, 2, 2, 3, 3, 3, 3)
    free, bits, L = 8, 2, 2
    n_total, m = len(weights), bits*free
    field_bits = 11
    q = 1 << field_bits
    theta, bias, eta = Fraction(1, 1 << bits), Fraction(m, q), Fraction(3, 8)
    hist = trace_family(m, field_bits, q + 5)
    chars = walsh(hist)
    assert chars[0] == q*q
    assert min(chars[1:]) >= 0 and max(chars[1:]) <= (m-1)*q

    draws = Counter()
    for word, count in enumerate(hist):
        holes = sum((not (word & (((1 << bits)-1) << (bits*i)))) << i for i in range(free))
        draws[holes] += count
    assert sum(draws.values()) == q*q
    W = sum(weights)
    costs = {h: weight(h, weights) for h in draws}
    affordable = {h for h in draws if draws[h] and costs[h] <= eta*W}
    rejected_draws = sum(c for h,c in draws.items() if h not in affordable)
    frozen = ((1 << n_total)-1) ^ ((1 << free)-1)
    assert rejected_draws > 0 and all(not (h & frozen) for h in draws)
    assert max(costs[h] for h in affordable) > 0

    counts = {}
    for size in range(L+2):
        for s in all_subsets(free, size):
            counts[s] = sum(c for h,c in draws.items() if h & s == s)
            error = abs(Fraction(counts[s], q*q) - theta**size)
            assert error <= bias
    cost_checks = 0
    for size in range(L+1):
        for s in all_subsets(free, size):
            assert counts[s] > 0
            cond = Fraction(sum(c*costs[h] for h,c in draws.items() if h & s == s), counts[s])
            # Direct conditional sum must agree with its decomposition into
            # the forced costs and the other individual (L+1)-guard events.
            w = costs[s]
            formula = w + sum(weights[i]*Fraction(counts[s | (1 << i)], counts[s])
                              for i in range(free) if not (s >> i & 1))
            ratio_bound = (theta**(size+1) + bias)/(theta**size - bias)
            bound = w + (sum(weights[:free])-w)*ratio_bound
            assert cond == formula and cond <= bound < eta*W
            assert any((h & s) == s for h in affordable)
            cost_checks += 1
    return (weights, free, eta, affordable, q*q, rejected_draws, len(counts),
            cost_checks, Fraction(max(chars[1:]), q*q))


def signs(right, u, v):
    return (((right >> abs(u)-1) & 1) ^ (u < 0),
            ((right >> abs(v)-1) & 1) ^ (v < 0))


def fails(block, left, right):
    pole, u, v = block
    a, b = signs(right, u, v)
    return (left == pole) + a + b == 2


def restoration(weights, free, eta, affordable):
    n = len(weights)
    masks = (1 << n)-1
    pinned = masks ^ ((1 << free)-1)
    groups = []
    for i, d in enumerate(weights):
        group = []
        for j in range(d):
            u = 1 + ((i+j) % 4)
            v = 1 + (u % 4)
            if i >= free:
                # Pinned guards activate equalities, allowing both constants.
                block = (i % 2, u, v)
            elif i in (0, 1, 3):
                # At right zero these controls can receive conflicting demands.
                # All pass at right one regardless of their settings.
                block = (j % 2, -u, -v)
            else:
                block = (i % 2, u, v)
            group.append(block)
        groups.append(group)
    assert sum(map(len, groups)) == sum(weights)

    W = sum(weights)
    restored = positive = 0
    max_loss = Fraction()
    for right in range(16):
        losses = [[sum(fails(b, a, right) for b in group) for a in (0, 1)] for group in groups]
        # A fixed pair of right literals makes at most one guard setting fail.
        assert all(sum(c) <= len(g) for c,g in zip(losses, groups))
        if any(losses[i][i % 2] for i in range(free, n)):
            continue
        for seed in affordable:
            remaining = ((1 << free)-1) ^ seed
            for side in (0b10101010, 0b11110000, 0b00100101):
                slices = [remaining & side, remaining & ~side]
                drop = min(slices, key=lambda s: weight(s, weights))
                omitted = seed | drop
                assert not (omitted & pinned)
                w_omit = weight(omitted, weights)
                assert 2*w_omit <= W + weight(seed, weights) <= (1+eta)*W
                if any(min(losses[i]) for i in range(free) if not (omitted >> i & 1)):
                    continue
                # Fix a genuinely passing retained word before restoring.
                left = [i % 2 if i >= free else min(range(2), key=losses[i].__getitem__) for i in range(n)]
                for i in range(n):
                    if omitted >> i & 1:
                        left[i] = int(losses[i][1] < losses[i][0])
                    else:
                        assert losses[i][left[i]] == 0
                assert all(left[i] == i % 2 for i in range(free,n))
                loss = sum(fails(b, left[i], right) for i,group in enumerate(groups) for b in group)
                raw = Fraction(loss, 3*W)
                assert 2*loss <= w_omit and raw <= (1+eta)/12
                max_loss = max(max_loss, raw)
                restored += 1
                positive += loss > 0
    assert positive and positive < restored
    return restored, positive, max_loss


if __name__ == '__main__':
    (weights, free, eta, affordable, seeds, filtered,
     zero_events, costs, max_bias) = cover_control()
    total, positive, worst = restoration(weights, free, eta, affordable)
    print(f'{seeds:,} trace seeds, all 65,535 nonconstant parities checked, max bias {max_bias}. '
          f'{zero_events} joint zero events, {costs} conditional weighted expectations.')
    print(f'{len(affordable)} distinct affordable omissions cover all up-to-two free-guard sets; '
          f'{filtered:,} overweight seed draws rejected; four frozen guards always retained.')
    print(f'{total:,} pinned raw restorations, {positive:,} with positive loss; '
          f'maximum {worst} versus bound {(1+eta)/12}.')
