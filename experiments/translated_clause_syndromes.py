"""Controls for decoding translated raw clause flags. Uses only the standard library."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from random import Random


def pattern(word, scope):
    return sum(((word >> site) & 1) << port for port, site in enumerate(scope))


def flags(word, clauses):
    return sum((pattern(word, scope) == bad) << i for i, (scope, bad) in enumerate(clauses))


def repair(word, radius, clauses):
    for scope, bad in clauses:
        if pattern(word, scope) == bad:
            if radius:
                for site in scope:
                    result = repair(word ^ (1 << site), radius - 1, clauses)
                    if result is not None:
                        return result
            return None
    return word


def random_split_half(rng, held, query, count, tolerance):
    # Re-query the same held symbols. The caller receives no hidden center.
    k = len(held)
    anchor = [rng.randrange(8) for _ in held]
    initial = query(anchor)
    free = [i for i in range(k) if not held[i]]
    loss = {i: [0] * 8 for i in free}
    accepted = 0
    for _ in range(12 * count):
        row = [anchor[i] if held[i] else rng.randrange(8) for i in range(k)]
        result = query(row)
        if sum(result[i] != initial[i] for i in range(k) if held[i]) > 2 * tolerance:
            continue
        for i in free:
            if result[i]:
                for symbol in range(8):
                    loss[i][symbol] += symbol != row[i]
            else:
                loss[i][row[i]] += 1
        accepted += 1
        if accepted == count:
            return {i: min(range(8), key=loss[i].__getitem__) for i in free}
    return None


def noisy_query_control():
    rng = Random(5727)
    k = 72
    hidden = [rng.randrange(8) for _ in range(k)]
    forbidden = [value ^ rng.randrange(1, 8) for value in hidden]
    z = [a ^ b for a, b in zip(hidden, forbidden)]
    distractor = [value ^ 7 for value in z]
    # The seven ordinary clauses per triple force a unique genuine assignment.
    clauses = [(tuple(range(3*i, 3*i + 3)), bad)
               for i in range(k) for bad in range(8) if bad != hidden[i]]
    scopes = [tuple(range(3*i, 3*i + 3)) for i in range(k)]
    for i in range(k - 1):
        scope = (scopes[i][1], scopes[i][2], scopes[i + 1][0])
        bits = ((hidden[i] >> 1) & 3) + ((hidden[i + 1] & 1) << 2)
        clauses.append((scope, bits ^ 7))

    def oracle(inputs):
        center = z if rng.randrange(2) == 0 else distractor
        result = [value == corner for value, corner in zip(inputs, center)]
        j = rng.randrange(k)
        result[j] = not result[j]
        return result

    best = 3*k
    for attempt in range(1, 65):
        held = [bool(rng.randrange(2)) for _ in range(k)]
        first = random_split_half(rng, held, oracle, 132, 1)
        second = random_split_half(rng, [not b for b in held], oracle, 132, 1)
        if first is None or second is None:
            continue
        labels = first | second
        candidate = sum((labels[i] ^ forbidden[i]) << (3*i) for i in range(k))
        target = sum(v << (3*i) for i, v in enumerate(hidden))
        best = min(best, (target ^ candidate).bit_count())
        found = repair(candidate, 3, clauses)
        if found is not None:
            assert found == target and flags(found, clauses) == 0
            # Exercise the repair search separately even when the sampled word is exact.
            assert repair(found ^ 0b111, 3, clauses) == target
            return attempt, len(clauses), best
    raise AssertionError(("recovery failed on the finite mixture", best))


def conditional_majorities(atom, mask, width, marginal, normalizer):
    word = 0
    for bit in range(width):
        site = 1 << bit
        ones = 0 if mask & site and not atom & site else marginal(mask | site, atom | site)
        if 2 * ones >= normalizer:
            word |= site
    return word


def heavy_atoms(selected, width, lower, marginal):
    prefixes = [0]
    mask = 0
    for bit in range(width):
        site = 1 << bit
        if not selected & site:
            continue
        mask |= site
        prefixes = [child for prefix in prefixes for child in (prefix, prefix | site)
                    if marginal(mask, child) >= lower]
    return prefixes


def ball_controls():
    cases = atoms = 0
    for width, center, t in [(5, 19, 1), (6, 43, 2)]:
        words = range(1 << width)
        shell = [x for x in words if (x ^ center).bit_count() == t]
        weights = Counter({x: 2 for x in shell})
        weights[center ^ ((1 << width) - 1)] += len(shell)
        total = sum(weights.values())
        p = Fraction(2, 3)
        q = p / (1 << t)
        for rho in [Fraction(1, 2), Fraction(1, 4)]:
            near_total = far_total = Fraction(0)
            radius = min(t + 1, width)
            for mask in words:
                def marginal(subset, atom):
                    return sum(w for x, w in weights.items() if x & subset == atom)
                prob = rho**mask.bit_count() * (1-rho)**(width - mask.bit_count())
                atom = center & mask
                near = sum(w for x, w in weights.items() if x & mask == atom
                           and (x ^ center).bit_count() <= t)
                far = sum(w for x, w in weights.items() if x & mask == atom
                          and (x ^ center).bit_count() > radius)
                near_total += prob * near / total
                far_total += prob * far / total
                listed = heavy_atoms(mask, width, q*total/4, marginal)
                if near >= q*total/4:
                    assert atom in listed
                for chosen in listed:
                    size = marginal(mask, chosen)
                    majority = conditional_majorities(chosen, mask, width, marginal, size)
                    distance_sum = sum(w * (x ^ center).bit_count()
                                       for x, w in weights.items() if x & mask == chosen)
                    assert (majority ^ center).bit_count() * size <= 2*distance_sum
                    atoms += 1
                cases += 1
            assert near_total >= p*(1-rho)**t
            assert far_total <= (1-rho)**radius
    return cases, atoms


def information_and_action_controls():
    # The Fano plane is a linear triple system with all site degrees three.
    clauses = [(tuple((i + j) % 7 for j in (0, 1, 3)), (5*i + 1) % 8) for i in range(7)]
    table = [flags(x, clauses) for x in range(128)]
    groups = defaultdict(list)
    for x, syndrome in enumerate(table):
        groups[syndrome].append(x)
    comparisons = 0
    for shift in range(1, 128):
        optimum = sum(max(Counter(table[x ^ shift] for x in group).values())
                      for group in groups.values())
        moved_site = (shift & -shift).bit_length() - 1
        clause = next(scope for scope, _ in clauses if moved_site in scope)
        pivot = next(i for i in clause if i != moved_site)
        # At this pivot the target context occurs with at least (1/4)(3/4)^2.
        theta = Fraction(9, 64)
        assert Fraction(optimum, 128) <= 1 - theta/2
        pairs = sum(table[x] == table[x ^ (1 << pivot)]
                    and table[x ^ shift] != table[x ^ shift ^ (1 << pivot)] for x in range(128))
        assert pairs >= 128*theta
        comparisons += len(groups)

    def refined(x, orbit):
        tables = []
        for scope, forbidden in clauses:
            shifts = sorted({pattern(a, scope) for a in orbit})
            local = pattern(x, scope)
            tables.append(tuple(local ^ shift == forbidden for shift in shifts))
        return tuple(tables)

    fibers = 0
    for gens in [(3,), (5, 33), (15, 51, 85), (1, 2, 4, 8, 16, 32, 64)]:
        orbit = {0}
        for g in gens:
            orbit.update([a ^ g for a in orbit])
        initial = 77
        candidates = {initial ^ a for a in orbit}
        by_label = defaultdict(set)
        for x in candidates:
            by_label[refined(x, orbit)].add(x)
        for label, actual in by_label.items():
            rep = min(actual)
            active = [s for i, (s, _) in enumerate(clauses) if any(label[i])]
            consistent = {x for x in candidates if all(pattern(x, s) == pattern(rep, s)
                                                       for s in active)}
            assert consistent == actual
            fibers += 1
    return comparisons, fibers


def split_and_phase_identities():
    controls = 0
    # Exhaust all retained sets in a small block model, checking the binomial
    # sampling of the error mask before conditioning on the anchor.
    for k in range(1, 7):
        for e in range(1 << k):
            seen = Counter((s & e).bit_count() for s in range(1 << k))
            assert all(value == comb(e.bit_count(), j) * 2**(k-e.bit_count())
                       for j, value in seen.items())
            controls += 1
    size = 8
    for phase in range(1 << size):
        signs = [1 - 2*((phase >> a) & 1) for a in range(size)]
        spectrum = [sum(val * (-1)**((a & y).bit_count() % 2)
                        for a, val in enumerate(signs)) for y in range(size)]
        for b in range(size):
            lhs = sum(c*c * (-1)**((b & y).bit_count() % 2) for y, c in enumerate(spectrum))
            rhs = size * sum(signs[a] * signs[a ^ b] for a in range(size))
            assert lhs == rhs
            controls += 1
    return controls


if __name__ == "__main__":
    print("Noisy oracle recovery (trials, raw clauses, site errors before repair):", noisy_query_control())
    print("Hamming ball split cases and conditional majorities:", ball_controls())
    print("Syndrome fiber predictions and refined target fibers:", information_and_action_controls())
    print("Error splits and measured phase identities:", split_and_phase_identities())
