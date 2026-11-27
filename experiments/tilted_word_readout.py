"""Exact tilted-state measurement controls and a sampled recovery on raw clauses."""

from bisect import bisect_right
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm, prod
from random import Random


def sign(mask):
    return 1 - 2*(mask.bit_count() % 2)


def vector(n, t, word):
    return [sign(word & x)*t**x.bit_count() for x in range(1 << n)]


def partials(n):
    for digits in product((-1, 0, 1), repeat=n):
        mask = sum((a >= 0) << i for i, a in enumerate(digits))
        bits = sum((a == 1) << i for i, a in enumerate(digits))
        yield mask, bits


def measured(n, t, amplitudes):
    """Born law for the full product POVM on any real pure state, unnormalized."""
    norm = sum(a*a for a in amplitudes)
    law = {}
    for mask, bits in partials(n):
        k = mask.bit_count()
        # The erasure bra is proportional to <0|. The conclusive bras are
        # proportional to (t, +/-1) on the reported coordinates.
        contraction = sum(a*sign(x & bits)*t**(k-x.bit_count())
                          for x, a in enumerate(amplitudes) if x & ~mask == 0)
        law[mask, bits] = contraction**2*(1-t*t)**(n-k)/(2**k*norm)
    assert sum(law.values()) == 1
    return law


def fidelity(vec, ref):
    return Q(sum(a*b for a, b in zip(vec, ref))**2,
             sum(a*a for a in vec)*sum(a*a for a in ref))


def effects_and_percolation():
    compatibility = erasures = kernel = 0
    n = 4
    for t in (Q(1, 3), Q(3, 4), Q(12, 13), Q(1)):
        refs = [vector(n, t, w) for w in range(1 << n)]
        rng = Random(190)
        states = [refs[3], [a-b for a, b in zip(refs[0], refs[15])]]
        states += [[rng.randrange(-5, 6) for _ in range(1 << n)] for _ in range(4)]
        for vec in states:
            norm = sum(a*a for a in vec)
            law = measured(n, t, vec)
            for w, ref in enumerate(refs):
                compatible = sum(p for (mask, bits), p in law.items() if (bits ^ w) & mask == 0)
                assert compatible >= fidelity(vec, ref)
                compatibility += 1
            for required in range(1 << n):
                erased = sum(p for (mask, _), p in law.items() if not mask & required)
                raw = sum(a*a for x, a in enumerate(vec) if not x & required)
                assert erased == (1-t*t)**required.bit_count()*raw/norm
                assert erased <= (1-t*t)**required.bit_count()
                erasures += 1
            # All equalities on the four-site path: solution span is generated
            # by two nonorthogonal states, so use its inverse Gram matrix.
            a, b = refs[0], refs[15]
            aa = sum(v*v for v in a)
            ab = sum(v*w for v, w in zip(a, b))
            m = sum(v*w for v, w in zip(a, vec))
            k = sum(v*w for v, w in zip(b, vec))
            occupancy = (aa*(m*m+k*k)-2*ab*m*k)/((aa*aa-ab*ab)*norm)
            extendible = sum(p for (mask, bits), p in law.items() if bits in (0, mask))
            assert extendible >= occupancy
            for length in range(1, n+1):
                blocked = sum(p for (mask, _), p in law.items()
                              if any(mask & (((1 << length)-1) << j) == 0
                                     for j in range(n-length+1)))
                assert blocked <= (n-length+1)*(1-t*t)**length
                kernel += 1
    return compatibility, erasures, kernel


def amplification():
    prices = 0
    for t, u in ((Q(1, 3), Q(2, 3)), (Q(2, 3), Q(1)), (Q(3, 4), Q(3, 4))):
        lam = (1-t*t)/(1+t*t)
        final_lam = (1-u*u)/(1+u*u)
        for n in range(1, 6):
            # Walsh eigenvalues of the Gram matrix for all possible words.
            spectrum = [sum(sign(s & x)*lam**x.bit_count() for x in range(1 << n))
                        for s in range(1 << n)]
            assert min(spectrum) == (1-lam)**n
            price = ((1-lam)/(1-final_lam))**n
            for w in range(1 << n):
                before, target = vector(n, t, w), vector(n, u, w)
                after = [a*(t/u)**(n-x.bit_count()) for x, a in enumerate(before)]
                assert after == [(t/u)**n*a for a in target]
                probability = sum(a*a for a in after)/sum(a*a for a in before)
                assert probability == price
                assert probability*(1-final_lam)**n == min(spectrum)
                prices += 1
    return prices


def block_projector(length, t, bad):
    """Pull one physical forbidden-literal projector back to the two code words."""
    words = [vector(length, t, ((1 << length)-1)*b) for b in (0, 1)]
    norm = (1+t*t)**length
    overlap = sum(a*b for a, b in zip(*words))/norm
    # The normalized physical projector has direction (t,(-1)^bad).
    d = (t, (-1)**bad)
    physical = {}
    for i, j in product(range(2), repeat=2):
        term = Q(0)
        for tail in range(0, 1 << length, 2):
            a = sum(words[i][tail+b]*d[b] for b in range(2))
            b = sum(words[j][tail+c]*d[c] for c in range(2))
            term += a*b
        physical[i, j] = term/((1+t*t)*norm)
    s_eff = (1-overlap)/(1+overlap)
    logical = {(i, j): s_eff*(1+(-1)**(i+bad))*(1+(-1)**(j+bad))/(1+s_eff)**2
               for i, j in product(range(2), repeat=2)}
    lam = (1-t*t)/(1+t*t)
    factor = (1-lam**2)/(1-overlap**2)
    assert overlap == lam**length and Q(1, length) <= factor <= 1
    assert all(physical[key] == factor*q for key, q in logical.items())
    return physical, logical, factor


def repetition():
    blocks = clauses = 0
    for t in (Q(1, 3), Q(3, 4), Q(1)):
        tables = {}
        for length, bad in product(range(1, 7), range(2)):
            tables[length, bad] = block_projector(length, t, bad)
            blocks += 4
        # Different block sizes give a nonuniform effective old clause.
        for bads in product(range(2), repeat=3):
            tabs = [tables[length, bad] for length, bad in zip((2, 3, 4), bads)]
            for i, j in product(range(8), repeat=2):
                keys = [((i >> k) & 1, (j >> k) & 1) for k in range(3)]
                lhs = prod(tab[0][key] for tab, key in zip(tabs, keys))
                rhs = prod(tab[2] for tab in tabs)*prod(tab[1][key] for tab, key in zip(tabs, keys))
                assert lhs == rhs
                clauses += 1
    return blocks, clauses


def raw_instance(n, secret):
    # A unique initial triple followed by a chain of signed three-site XOR tests.
    clauses = [(7, b) for b in range(8) if b != secret & 7]
    for i in range(3, n):
        mask = 7 << (i-2)
        rhs = sign(secret & mask)
        clauses.extend((mask, b << (i-2)) for b in range(8) if sign(b) != rhs)
    return clauses


def repair(word, clauses, radius):
    bad = next((scope for scope, corner in clauses if word & scope == corner), None)
    if bad is None:
        return word
    if not radius:
        return None
    while bad:
        site = bad & -bad
        corrected = repair(word ^ site, clauses, radius-1)
        if corrected is not None:
            return corrected
        bad ^= site
    return None


def exact_draw_table(law):
    denominator = lcm(*(p.denominator for p in law.values()))
    ends, outputs, running = [], [], 0
    for outcome, p in law.items():
        if p:
            running += int(p*denominator)
            ends.append(running)
            outputs.append(outcome)
    assert running == denominator
    return ends, outputs, denominator


def mixture_sampler(n, secret, rng):
    # 13% true tilted product, 26% nearby word, 52% antipode, 9% of a product
    # of entangled two-qubit blocks. All weights and discrete draws are exact.
    pair_tables = [exact_draw_table(measured(2, Q(3, 4), a))
                   for a in ((1, -1, 2, 3), (-3, 1, 1, 2))]
    near, far = secret ^ 1, secret ^ ((1 << n)-1)

    def draw():
        mode = rng.randrange(100)
        if mode < 91:
            w = secret if mode < 13 else (near if mode < 39 else far)
            # For t=3/4, 2t^2/(1+t^2)=18/25.
            mask = sum((rng.randrange(25) < 18) << j for j in range(n))
            return mask, mask & w
        mask = bits = 0
        for j in range(0, n, 2):
            ends, outputs, den = pair_tables[(j//2) % 2]
            local_m, local_b = outputs[bisect_right(ends, rng.randrange(den))]
            mask |= local_m << j
            bits |= local_b << j
        return mask, bits
    return draw


def majority(n, samples):
    votes = [0]*n
    for mask, bits in samples:
        while mask:
            site = mask & -mask
            votes[site.bit_length()-1] += 1 if bits & site else -1
            mask ^= site
    return sum((votes[i] > 0) << i for i in range(n))


def anchor_search(n, draw, clauses, rng_trials=36):
    for attempt in range(1, rng_trials+1):
        anchor_mask, anchor_bits = draw()
        kept = []
        for _ in range(1800):
            mask, bits = draw()
            if (bits ^ anchor_bits) & mask & anchor_mask == 0:
                kept.append((mask, bits))
                if len(kept) == 128:
                    break
        if len(kept) < 128:
            continue
        center = majority(n, kept)
        solution = repair(center, clauses, 2)
        if solution is not None:
            return solution, (solution ^ center).bit_count(), attempt
    return None


def sampled_recovery():
    n = 32
    repairs, trials, naive_distance = 0, 0, n
    for seed in range(10):
        rng = Random(3600+seed)
        secret = rng.randrange(1 << n)
        clauses = raw_instance(n, secret)
        draw = mixture_sampler(n, secret, rng)
        naive = majority(n, [draw() for _ in range(600)])
        naive_distance = min(naive_distance, (naive ^ secret).bit_count())
        assert repair(naive, clauses, 2) is None
        # Decoder has only the source clauses and callable measurement sampler.
        result = anchor_search(n, draw, clauses)
        assert result is not None
        word, edits, used = result
        assert word == secret and all(word & mask != corner for mask, corner in clauses)
        repairs += edits > 0
        trials += used
    assert 0 < repairs <= 10
    return 10, repairs, trials, naive_distance


def tag_elimination(rows, active, positive, n):
    """Test the rank and solve every reported GF(2) equation, if unique."""
    pivots = {}
    consistent = True
    for i, row in enumerate(rows):
        if not active & (1 << i):
            continue
        rhs = (positive >> i) & 1
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row, rhs
                break
            other, val = pivots[j]
            row, rhs = row ^ other, rhs ^ val
        else:
            if rhs:
                consistent = False
    if not consistent or len(pivots) < n:
        return len(pivots), None
    word = 0
    for j in range(n):
        row, rhs = pivots[j]
        word |= (rhs ^ ((word & row).bit_count() % 2)) << j
    return n, word


def tag_controls():
    n, m = 2, 4
    t = Q(12, 13)
    s = t*t
    mask_masses = [s**mask.bit_count()*(1-s)**(m-mask.bit_count()) for mask in range(1 << m)]
    rng = Random(278)
    states = [[rng.randrange(-4, 5) for _ in range(1 << m)] for _ in range(3)]
    # This state exactly realizes the worst allowed erasure rate at each tag.
    states += [[1]+[0]*((1 << m)-1)]
    mask_laws = []
    prefixes = 0
    for vec in states:
        law = measured(m, t, vec)
        by_mask = [sum(w for (a, _), w in law.items() if a==mask) for mask in range(1 << m)]
        mask_laws.append(by_mask)
        for level in range(m):
            relevant = (1 << level)-1
            mass, concl = {}, {}
            for (a, b), w in law.items():
                key = (a & relevant, b & relevant)
                mass[key] = mass.get(key, 0)+w
                if a & (1 << level):
                    concl[key] = concl.get(key, 0)+w
            for key, w in mass.items():
                if w:
                    assert concl.get(key, 0) >= s*w
                    prefixes += 1
    assert mask_laws[-1] == mask_masses

    failures = []
    for rows in product(range(1 << n), repeat=m):
        bad = [i for i in range(1 << m) if tag_elimination(rows, i, 0, n)[0] < n]
        backbone = sum(mask_masses[i] for i in bad)
        failures.append(backbone)
        for law in mask_laws:
            assert sum(law[i] for i in bad) <= backbone
    mean = sum(failures)/len(failures)
    # Independent finite-field rank calculation, conditioned on K selected rows.
    theoretical = Q(0)
    for k in range(m+1):
        full = 0 if k<n else prod(1-Q(2**j, 2**k) for j in range(n))
        theoretical += comb(m,k)*s**k*(1-s)**(m-k)*(1-full)
    assert mean == theoretical
    num_bad = sum(b > Q(1,2) for b in failures)
    assert 0 < num_bad < len(failures) and Q(num_bad, len(failures)) <= 2*mean

    # Real six-site source: two old sites satisfying odd parity, two equality
    # tags and two independently printed three-site XOR output gates. No other
    # helpers are needed. Begin with a superposition of its two full solutions.
    rows = (1, 2, 3, 3)
    def encode(w):
        tags = sum(((row & w).bit_count() % 2) << j for j, row in enumerate(rows))
        return w | (tags << n)
    full_a, full_b = (vector(n+m, t, encode(w)) for w in (1, 2))
    vec = [a+2*b for a, b in zip(full_a, full_b)]
    norm = sum(a*a for a in vec)
    # Trace out the old two sites, then measure only the tags.
    actual = {}
    for old in range(1 << n):
        block = vec[old::1 << n]
        weight = sum(v*v for v in block)/norm
        for out, probability in measured(m, t, block).items():
            actual[out] = actual.get(out, 0)+weight*probability
    assert sum(actual.values()) == 1
    recovered = Q(0)
    for (a, b), mass in actual.items():
        if mass == 0:
            continue
        assert any(((((encode(w) >> n) ^ b) & a) == 0) for w in (1, 2))
        rank, guess = tag_elimination(rows, a, b, n)
        if rank == n:
            assert guess in (1, 2)
            recovered += mass
    backbone_failure = sum(mask_masses[a] for a in range(1 << m)
                           if tag_elimination(rows, a, 0, n)[0] < n)
    assert recovered >= 1-backbone_failure and recovered > Q(9,10)
    return len(failures), num_bad, prefixes, len(mask_laws)*len(failures), recovered

if __name__ == '__main__':
    print('Compatibility, erasure and path completion comparisons:', effects_and_percolation())
    print('Exact optimal amplification probabilities:', amplification())
    print('Repetition literal and clause matrix elements:', repetition())
    codes, failures, prefixes, laws, success = tag_controls()
    print('Dense tag codes, failures above one half, conditional flag tests, law comparisons, exact-model recovery:',
          codes, failures, prefixes, laws, f'{float(success):.6f}')
    print('Sampled hidden-word recoveries, repairs, anchor trials, minimum naive distance:', sampled_recovery())
