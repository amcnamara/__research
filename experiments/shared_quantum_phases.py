"""Exact source-clause phase, cyclic clique, and shift-fingerprint controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def times(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def conjugate(a):
    return a[0], -a[1]


def norm(a):
    return a[0]**2 + a[1]**2


def signed(a, negative):
    return (-a[0], -a[1]) if negative else a


def restrict(word, sites):
    return sum(((word >> v) & 1) << i for i, v in enumerate(sites))


def full_masses(scopes, phases, n, fair=False):
    amplitudes = []
    for x in range(1 << n):
        power = x.bit_count() if fair else 0
        power += sum(table[restrict(x, scope)] for scope, table in zip(scopes, phases))
        amplitudes.append(UNITS[power % 4])
    step = 1
    while step < len(amplitudes):
        for start in range(0, len(amplitudes), 2*step):
            for j in range(start, start+step):
                a, b = amplitudes[j], amplitudes[j+step]
                amplitudes[j], amplitudes[j+step] = plus(a, b), plus(a, signed(b, True))
        step *= 2
    return [norm(z) for z in amplitudes]


def star_checks():
    rng = Random(324)
    scopes = [(0,1,2), (0,3,4), (1,5,6), (2,7,8)]
    exact = fair_unowned = 0
    for example in range(48):
        fair = example >= 24
        labels = (0, 2) if fair else range(4)
        phases = [[rng.choice(labels) for _ in range(8)] for _ in scopes]
        # Some fair cases have complete external dephasing at each head.
        if example >= 36:
            for i in range(1, 4):
                phases[i] = [2*((w & 1) & ((w >> 1) & 1)) for w in range(8)]
        masses = full_masses(scopes, phases, 9, fair)
        assert sum(masses) == 4**9
        if fair:
            for i in range(9):
                assert 2*sum(v for w,v in enumerate(masses) if w & (1 << i)) == sum(masses)
        channel = []
        for h in phases[1:]:
            total = (0, 0)
            for z in range(0, 8, 2):
                total = plus(total, UNITS[(h[z]-h[z+1]) % 4])
            channel.append(total)  # 4 times the true overlap.
        core = [UNITS[(w.bit_count()*fair + phases[0][w]) % 4] for w in range(8)]
        for y in range(8):
            contraction = (0, 0)
            for x, v in product(range(8), repeat=2):
                value = times(core[x], conjugate(core[v]))
                for i, overlap in enumerate(channel):
                    if not ((x ^ v) & (1 << i)):
                        value = times(value, (4, 0))
                    else:
                        value = times(value, conjugate(overlap) if x & (1 << i) else overlap)
                contraction = plus(contraction, signed(value, ((x ^ v) & y).bit_count() % 2))
            direct = sum(masses[y::8])
            assert contraction[1] == 0 and direct == 64*contraction[0]
            exact += 1
            if fair:
                unowned = True
                for i, external in enumerate(channel):
                    internal = (0, 0)
                    for u in range(8):
                        if not u & (1 << i):
                            internal = plus(internal, UNITS[(phases[0][u]-phases[0][u | (1 << i)]) % 4])
                    unowned &= norm(external) <= norm(internal)
                if unowned:
                    assert direct*3200 >= sum(masses)
                    fair_unowned += 1
    return exact, fair_unowned


def match_pairs(remaining, unused):
    if not remaining:
        return []
    for pair in combinations(sorted(set(remaining[0]) & unused), 2):
        result = match_pairs(remaining[1:], unused.difference(pair))
        if result is not None:
            return [pair, *result]
    return None


def matching_checks():
    # A single incidence cycle of length eight; the private third sites are 4..7.
    scopes = [(i, (i+1) % 4, i+4) for i in range(4)]
    forbidden = [1, 5, 2, 4]
    verified = infeasible = 0
    for pins in product((None, 0, 1), repeat=8):
        free = {i for i, v in enumerate(pins) if v is None}
        live = [e for e, scope in enumerate(scopes)
                if not any(pins[v] is not None and pins[v] != ((forbidden[e] >> j) & 1) for j, v in enumerate(scope))]
        pairs = match_pairs([scopes[e] for e in live], free)
        if pairs is None:
            infeasible += 1
            continue
        base = sum(int(v == 1) << i for i, v in enumerate(pins))
        assigned = set()
        directions = []
        for e, (i, j) in zip(live, pairs):
            a = (forbidden[e] >> scopes[e].index(i)) & 1
            b = (forbidden[e] >> scopes[e].index(j)) & 1
            base |= (1 ^ a ^ b) << i
            assigned.update((i,j))
            directions.append((1 << i) | (1 << j))
        directions.extend(1 << i for i in free-assigned)
        words = [base]
        for d in directions:
            words.extend([v ^ d for v in words])
        assert all(all(restrict(w, s) != f for s,f in zip(scopes, forbidden)) for w in words)
        assert all(sum((w >> i) & 1 for w in words)*2 == len(words) for i in free)
        verified += 1
    return verified, infeasible


def cyclic_cliques():
    groups = 4
    lines = [line for line in combinations(range(1,8), 3) if line[0]^line[1]^line[2] == 0]
    gauges = [84, 13, 108, 67]
    rows = []
    for g in range(groups):
        for line in lines:
            if line != (1, 2, 3):
                sites = tuple(7*g+i-1 for i in line)
                rows.append((sites, restrict(gauges[g], [i-1 for i in line]) ^ 1))
        others = [h for h in range(groups) if h != g]
        for (i,j), h in zip(combinations((1,2,3), 2), others):
            sites = (7*g+i-1, 7*g+j-1, 7*h+3)
            rows.append((sites, restrict(gauges[g], (i-1, j-1)) ^ 1))
    assert all(len(set(s) & set(t)) <= 1 for (s,_), (t,_) in combinations(rows, 2))
    neighbors = [set() for _ in range(groups*7)]
    for sites, _ in rows:
        for u,v in combinations(sites, 2):
            neighbors[u].add(v)
            neighbors[v].add(u)
    cliques = []
    def enumerate_seven(prefix, candidates):
        if len(prefix) == 7:
            cliques.append(tuple(prefix))
            return
        if len(prefix) + len(candidates) < 7:
            return
        for v in sorted(candidates):
            enumerate_seven(prefix + [v], {w for w in candidates & neighbors[v] if w > v})
    enumerate_seven([], set(range(7*groups)))
    assert set(cliques) == {tuple(range(7*g, 7*g+7)) for g in range(groups)}
    chosen = []
    for clique in cliques:
        def works(candidate):
            for sites, f in rows:
                overlap = [(i, clique.index(v)) for i,v in enumerate(sites) if v in clique]
                if len(overlap) < 2:
                    continue
                for orientation in (0, 1):
                    if all((((candidate >> j) & 1) ^ orientation) == ((f >> i) & 1) for i,j in overlap):
                        return False
            return True
        chosen.append(next(candidate for candidate in range(128) if works(candidate)))
    actual = []
    for orientations in range(1 << len(cliques)):
        word = 0
        for g,(clique, candidate) in enumerate(zip(cliques, chosen)):
            for j, site in enumerate(clique):
                word |= (((candidate >> j) ^ (orientations >> g)) & 1) << site
        assert all(restrict(word, s) != f for s,f in rows)
        actual.append(word)
    assert all(sum((word >> i)&1 for word in actual) == len(actual)//2 for i in range(7*groups))
    # Exact eighth-root exponents up to the common e^(i*pi/4).
    for x in range(128):
        bits = x.bit_count()
        assert ((-bits + 2*(bits*(bits-1)//2)) % 4) == (-(bits % 2) % 4)
    return len(rows), len(actual), len(cliques)


def homogeneous_kernel(width, equations):
    """A basis of bit vectors orthogonal to all row masks."""
    pivots = {}
    for row in equations:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    basis = []
    for free in range(width):
        if free in pivots:
            continue
        word = 1 << free
        for pivot, row in sorted(pivots.items()):
            if (row & word).bit_count() % 2:
                word |= 1 << pivot
        basis.append(word)
    return basis


def linear_combination(basis, mask):
    word = 0
    for index, element in enumerate(basis):
        if mask & (1 << index):
            word ^= element
    return word


def derivative_coefficients(monomials, direction, degree):
    active = set()
    for monomial in monomials:
        translated = monomial & direction
        subset = translated
        while subset:
            term = monomial ^ subset
            if term.bit_count() == degree:
                active.symmetric_difference_update([term])
            subset = (subset - 1) & translated
    return active


def period_basis(width, outputs):
    basis = [1 << i for i in range(width)]
    max_degree = max((term.bit_count() for f in outputs for term in f), default=0)
    for degree in reversed(range(max_degree)):
        equations = {}
        for i, direction in enumerate(basis):
            for j, monomials in enumerate(outputs):
                for term in derivative_coefficients(monomials, direction, degree):
                    key = (j, term)
                    equations[key] = equations.get(key, 0) | (1 << i)
        masks = homogeneous_kernel(len(basis), equations.values())
        basis = [linear_combination(basis, mask) for mask in masks]
    return basis


def affine_survivor(basis, offset, equations):
    """One word in offset+span(basis) orthogonal to all supplied rows."""
    width = len(basis)
    augmented = []
    for row in equations:
        coefficients = sum(((row & v).bit_count() % 2) << i for i, v in enumerate(basis))
        augmented.append((coefficients << 1) | ((row & offset).bit_count() % 2))
    # Homogenize using the low bit. A feasible vector has this bit set.
    for v in homogeneous_kernel(width + 1, augmented):
        if v & 1:
            return offset ^ linear_combination(basis, v >> 1)
    return None


def fingerprint_checks():
    rng = Random(38371)
    examples = [(3, [[i for i in range(8) if code & (1 << i)]]) for code in range(256)]
    for case in range(32):
        width = 5
        limit = 4 if case % 2 else 5
        outputs = [[mon for mon in range(1 << limit) if mon.bit_count() <= 3 and rng.randrange(4) == 0]
                   for _ in range(3)]
        examples.append((width, outputs))
    fourier_checks = slice_checks = 0
    for width, outputs in examples:
        size = 1 << width
        values = [tuple(sum((x & t) == t for t in monomials) % 2 for monomials in outputs)
                  for x in range(size)]
        basis = period_basis(width, outputs)
        periods = {linear_combination(basis, mask) for mask in range(1 << len(basis))}
        frequencies = []
        for y in range(size):
            amplitudes = Counter()
            for x, value in enumerate(values):
                amplitudes[value] += (-1) ** ((x & y).bit_count() % 2)
            frequencies.append(sum(a*a for a in amplitudes.values()))
        assert sum(frequencies) == size**2
        degree = max((term.bit_count() for f in outputs for term in f), default=0)
        for s in range(size):
            defects = sum(value != values[x ^ s] for x, value in enumerate(values))
            assert (s in periods) == (defects == 0)
            assert not defects or defects * 2**(degree-1) >= size
            excluded = sum(mass for y, mass in enumerate(frequencies) if (s & y).bit_count() % 2)
            assert 2*excluded == size*defects
            fourier_checks += 1
        # Include inconsistent affine systems and orientations different from zero.
        for _ in range(12):
            offset = rng.randrange(size)
            generating = [rng.randrange(size) for _ in range(rng.randrange(width+1))]
            rows = [rng.randrange(size) for _ in range(rng.randrange(width+1))]
            found = affine_survivor(generating, offset, rows)
            possible = {offset ^ linear_combination(generating, j) for j in range(1 << len(generating))}
            valid = {s for s in possible if all(not (s & y).bit_count() % 2 for y in rows)}
            assert found in valid if valid else found is None
            slice_checks += 1
    return len(examples), fourier_checks, slice_checks


def probe_distance_checks():
    # H={0,1}, A={2,3}: condition on the shared list of probes before counting overlap.
    size, repetitions = 4, 2
    for function_mask in range(1 << size):
        values = [(function_mask >> x) & 1 for x in range(size)]
        translations = ((0, 1), (2, 3))
        overlap_numerator = 0
        for probes in product(range(size), repeat=repetitions):
            distributions = [Counter(tuple(values[x ^ b] for x in probes) for b in group)
                             for group in translations]
            overlap_numerator += sum((distributions[0] & distributions[1]).values())
        overlap = Fraction(overlap_numerator, 2 * size**repetitions)
        cross_agreement = {s: Fraction(sum(v == values[x ^ s] for x, v in enumerate(values)), size)
                           for s in translations[1]}
        assert overlap >= max(a**repetitions for a in cross_agreement.values())
        assert overlap <= sum(a**repetitions for a in cross_agreement.values())
    # Explicit conditional XOR samplers for all pairs of Bernoulli laws on a 1/4 grid.
    cases = 0
    for p, q in product(range(5), repeat=2):
        distributions = [(p, 4-p), (q, 4-q)]
        for length in (2, 3):
            l1 = 0
            for word in product(range(2), repeat=length):
                masses = [0, 0]
                for choices in product(range(2), repeat=length):
                    mass = 1
                    for b, z in zip(choices, word):
                        mass *= distributions[b][z]
                    masses[sum(choices) % 2] += mass
                l1 += abs(masses[0]-masses[1])
            assert Fraction(l1, 2**length * 4**length) == Fraction(abs(p-q), 4)**length
            cases += 1
    return 1 << size, cases


if __name__ == "__main__":
    # The root in the near-fair branch is bounded by squaring positive rationals.
    b, t, b_prime = Fraction(49,100), Fraction(1,50), Fraction(47,96)
    assert b_prime == Fraction(1,2) - Fraction(1,100)/(1-2*t)
    assert (b_prime*b_prime*b-Fraction(1,100))**2 > (1+b_prime)**2*t/4
    assert b*t*t*(1-Fraction(3,8184)) > Fraction(1,8192)
    marginals, bounds = star_checks()
    feasible, infeasible = matching_checks()
    clauses, words, cliques = cyclic_cliques()
    print(f"Verified {marginals} exact exterior-channel row masses and {bounds} fair unowned-row bounds.")
    print(f"Verified full satisfying support on {feasible} matching patterns; {infeasible} have no two-site matching.")
    print(f"Recovered {cliques} source cliques, with all {words} orientations passing {clauses} cyclic clauses.")
    functions, shifts, systems = fingerprint_checks()
    probes, powers = probe_distance_checks()
    print(f"Verified {functions} exact period bases, {shifts} Fourier exclusions, and {systems} affine systems.")
    print(f"Verified {probes} coset-probe overlaps and {powers} XOR distance powers.")
