"""Exact compressed spectral readout on independent odd-parity triples."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb


def projection(state, site, outcome, blocks, degree):
    """Numerator of (I + outcome R_i)|state>, dropping a common factor 1/2."""
    block, axis = divmod(site, 3)
    shift = (axis+1) << (2*block)
    result = Counter(state)
    for word, mass in state.items():
        moved = word ^ shift
        if sum(bool((moved >> (2*j)) & 3) for j in range(blocks)) > degree:
            destination, sign = word, 1
        else:
            destination, sign = moved, (-1 if axis == 2 else 1)
        result[destination] += outcome*sign*mass
    return {w:a for w,a in result.items() if a}


def measured_distribution(order, blocks, degree):
    paths = [((), {0:1})]
    for site in order:
        new = []
        for answers, state in paths:
            for s in (-1, 1):
                branch = projection(state, site, s, blocks, degree)
                if branch:
                    new.append((answers+(s,),branch))
        paths = new
    probs = {w:Q(sum(x*x for x in v.values()),4**len(order)) for w,v in paths}
    assert sum(probs.values()) == 1
    return probs


def binomial_cdf(trials, max_success):
    return Q(sum(comb(trials,k)*3**k for k in range(min(max_success,trials)+1)),4**trials)


def controls():
    valid = [t for t in product((-1,1),repeat=3) if t[0]*t[1]*t[2] == -1]
    wrong = [t for t in product((-1,1),repeat=3) if t not in valid]
    blocks = 3
    words = [sum(w,()) for w in product(valid,repeat=blocks)]
    local = 0
    for degree in (1,2,3):
        for length in range(1,degree+1):
            for order in permutations(range(3*blocks),length):
                counts = Counter(tuple(w[i] for i in order) for w in words)
                truth = {a:Q(b,len(words)) for a,b in counts.items()}
                assert measured_distribution(order,blocks,degree) == truth
                local += 1
    tails = distributions = 0
    for blocks in range(1,6):
        for degree in range(1,min(blocks,3)+1):
            law = measured_distribution(range(3*blocks),blocks,degree)
            hist = Counter()
            for word,prob in law.items():
                chunks = [word[3*i:3*i+3] for i in range(blocks)]
                bad = [i for i,t in enumerate(chunks) if t not in valid]
                if bad:
                    assert all(t == (1,1,1) for t in chunks[bad[0]:])
                # Each forbidden corner is a distinct original proper ternary clause.
                loss = sum(t == f for t in chunks for f in wrong)
                assert loss == len(bad)
                hist[loss] += prob
            for b in range(blocks):
                assert sum(p for v,p in hist.items() if v <= b) == binomial_cdf(blocks-b-1,degree-1)
                tails += 1
            distributions += 1
    return local,distributions,tails


def all_order_checks():
    blocks, degree = 2, 1
    count = 0
    for order in permutations(range(6)):
        signs = [Q(0)] * 64
        availability = [Q(0)] * 64
        for word, probability in measured_distribution(order, blocks, degree).items():
            minus_mask = sum(1 << i for i, answer in enumerate(word) if answer < 0)
            signs[minus_mask] += probability
        for coins in range(64):
            current = mask = 0
            for i, site in enumerate(order):
                block, axis = divmod(site, 3)
                destination = current ^ ((axis + 1) << (2*block))
                weight = sum(bool((destination >> (2*b)) & 3) for b in range(blocks))
                if weight <= degree:
                    mask |= 1 << i
                    if coins & (1 << i):
                        current = destination
            availability[mask] += Q(1, 64)
        # Sum over supersets to test each prescribed subset of the six sites.
        for i in range(6):
            for mask in range(64):
                if not mask & (1 << i):
                    signs[mask] += signs[mask | (1 << i)]
                    availability[mask] += availability[mask | (1 << i)]
        assert all(x <= y for x, y in zip(signs, availability))
        assert all(2*signs[1 << i] == availability[1 << i] for i in range(6))
        count += 64
    return count


if __name__ == '__main__':
    print('Local ordered distributions, full laws, original loss CDFs:',controls())
    print('One-degree exact success at 64 blocks:',binomial_cdf(63,0))
    print('All-order prescribed-minus subset bounds:',all_order_checks())
