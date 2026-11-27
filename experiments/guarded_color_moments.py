"""Exact guarded clause, clone rounding and product-moment controls.

The independent rank-two color/graph controls are in affine_clause_projections.py:
[rank-two projector checker](affine_clause_projections.py). This file reuses
its actual coset ordering and checks tensor truncation on disjoint registers.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from affine_clause_projections import cosets, parity, rank, syndrome


def pattern(word, sites):
    return sum(((word >> site) & 1) << i for i, site in enumerate(sites))


def clause_loss(clauses, word):
    return sum(pattern(word, sites) == forbidden for sites, forbidden in clauses)


def frustrated_clauses(repetitions):
    # Four coefficient rows of J-I on F2^4 are invertible. Their even RHSs
    # force 0000, contradicted by the final singleton pin requiring one.
    clauses = []
    for triple in combinations(range(4), 3):
        clauses.extend((triple, q) for q in range(8) if parity(q))
    clauses.append(((0,), 0))
    return clauses * repetitions


def guard_formula(n_old, clauses, repetitions):
    blocks = []
    for index, (sites, corner) in enumerate(clauses):
        private = tuple(n_old + 4 * index + j for j in range(4))
        new = [(sites + tuple(private[j] for j in local), corner | bad << len(sites))
               for local, bad in frustrated_clauses(repetitions)]
        blocks.append((private, new))
    flattened = [i for private, _ in blocks for i in private]
    assert len(flattened) == len(set(flattened)) and all(i >= n_old for i in flattened)
    return blocks


def guarded_controls():
    checks = exhaustive = 0
    yes = [((0, 1, 2), 0), ((1, 2, 3), 0)]
    no = [((0, 1, 2), forbidden) for forbidden in range(8)]
    for repetitions in (1, 2):
        base = frustrated_clauses(repetitions)
        costs = [clause_loss(base, w) for w in range(16)]
        assert min(costs) == repetitions
        unpinned = [clause for clause in base if len(clause[0]) == 3]
        assert [w for w in range(16) if clause_loss(unpinned, w) == 0] == [0]
        for n, old, full_check in ((4, yes, True), (3, no, False)):
            blocks = guard_formula(n, old, repetitions)
            optima = []
            for x in range(1 << n):
                minimizing = x
                separate = 0
                for private, local in blocks:
                    scores = [clause_loss(local, x | (v << private[0])) for v in range(16)]
                    best = min(scores)
                    minimizing |= scores.index(best) << private[0]
                    separate += best
                flattened = [c for _, block in blocks for c in block]
                assert separate == clause_loss(flattened, minimizing) == repetitions * clause_loss(old, x)
                optima.append(separate)
                checks += 1
                if full_check:
                    # No use of independent block minimization in this minimum.
                    all_private = 1 << (4 * len(old))
                    direct = min(clause_loss(flattened, x | (v << n)) for v in range(all_private))
                    assert direct == separate
                    exhaustive += all_private
            assert min(optima) == (0 if full_check else repetitions)
    return checks, exhaustive


def clone_controls():
    # Two disjoint four-cycle clusters, one per original endpoint. Their
    # four external inequalities form a matching; no occurrence is reused.
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    expansion = min(Q(sum((i in subset) ^ (j in subset) for i, j in edges), len(subset))
                    for k in (1, 2) for subset in combinations(range(4), k))
    assert expansion == 1
    copies = 2
    comparisons = increases = 0
    for colors in (2, 3):
        summaries = []
        for subset in product(range(colors), repeat=4):
            plurality = max(range(colors), key=subset.count)
            changed = sum(c != plurality for c in subset)
            cross = sum(subset[i] != subset[j] for i, j in edges)
            assert 2 * cross >= expansion * changed
            summaries.append((subset, plurality, changed, cross))
        for left, right in product(summaries, repeat=2):
            a, ca, da, ea = left
            b, cb, db, eb = right
            external = sum(x == y for x, y in zip(a, b))
            rounded = 4 * int(ca == cb)
            assert rounded - external <= da + db <= copies * (ea + eb)
            assert rounded <= external + copies * (ea + eb)
            increases += rounded > external
            comparisons += 1
    assert increases > 0
    return comparisons, increases


def signed_moments(length, atoms):
    normalizer = sum(weight for _, weight in atoms)
    return [Q(sum(weight * (-1) ** parity(mask & word) for word, weight in atoms), normalizer)
            for mask in range(1 << length)]


def projector_test(n, forms, bad, vector, t, allowed):
    """Exact block Rayleigh numerator and mass on the cut boundary."""
    assert len(forms) == rank(forms) == 2
    counters = Counter()
    energy = boundary_mass = Q(0)
    for block in cosets(n, forms):
        weights = [(-1) ** parity(h & bad) * t ** (-s.bit_count()) for h, s in enumerate(block)]
        dot = sum(a * vector[s] for a, s in zip(weights, block))
        admitted = sum(allowed[s] for s in block)
        if admitted == len(block):
            assert dot == 0
            counters['interior'] += 1
        elif admitted == 0:
            assert dot == 0
            counters['outside'] += 1
        else:
            counters['boundary'] += 1
            counters['energetic boundary'] += dot != 0
            boundary_mass += sum(vector[s] ** 2 for s in block)
        energy += dot ** 2 / sum(a*a for a in weights)
    assert 0 <= energy <= boundary_mass
    return energy, boundary_mass, counters


def tensor_controls():
    # Register zero is an untruncated old two-bit color = 01. Registers 1,2
    # contain two separately indexed private color coordinates plus one extra
    # private bit. Register 3 is a genuinely truncated correlated spectator.
    specs = [(2, 2, [(1, 1)]),
             (3, 2, [(1, 1), (7, 2)]),
             (3, 2, [(2, 2), (6, 1)]),
             (2, 1, [(1, 1), (2, 3)])]
    offsets = [sum(s[0] for s in specs[:i]) for i in range(len(specs))]
    n = sum(s[0] for s in specs)
    indices = [tuple(range(o, o + s[0])) for o, s in zip(offsets, specs)]
    assert len(set().union(*(set(v) for v in indices))) == sum(map(len, indices)) == n
    moments = [signed_moments(width, atoms) for width, _, atoms in specs]

    def bit(register, within):
        return 1 << indices[register][within]

    # Vertex tests A!=00, B!=00, a mixed edge A!=B, and a second genuinely
    # mixed rank-two test. In the last one old0=1 makes failure impossible,
    # regardless of how both distinct private blocks are truncated.
    tests = [
        ('A vertex', [bit(1, 0), bit(1, 1)], 0),
        ('B vertex', [bit(2, 0), bit(2, 1)], 0),
        ('A-B edge', [bit(1, i) ^ bit(2, i) for i in range(2)], 0),
        ('guarded mixed', [bit(0, 0), bit(1, 0) ^ bit(2, 0)], 2),
    ]
    for atoms in product(*(s[2] for s in specs)):
        w = sum(atom[0] << o for atom, o in zip(atoms, offsets))
        assert all(syndrome(w, forms) != bad for _, forms, bad in tests)

    counts = Counter()
    for t in (Q(1, 2), Q(2, 3)):
        factors = [[t ** s.bit_count() * mu if s.bit_count() <= cutoff else Q(0)
                    for s, mu in enumerate(local)] for (_, cutoff, _), local in zip(specs, moments)]
        norm2 = [sum(a*a for a in factor) for factor in factors]

        def tensor(active):
            sizes = [specs[i][0] for i in active]
            parts = [[(s >> sum(sizes[:j])) & ((1 << width)-1)
                      for j, width in enumerate(sizes)] for s in range(1 << sum(sizes))]
            vec = [prod(factors[i][mask] for i, mask in zip(active, sub)) for sub in parts]
            ok = [all(mask.bit_count() <= specs[i][1] for i, mask in zip(active, sub)) for sub in parts]
            return vec, ok

        vector, allowed = tensor(list(range(len(specs))))
        assert sum(a*a for a in vector) == prod(norm2)
        for name, forms, bad in tests:
            support = forms[0] | forms[1]
            active = [i for i, ids in enumerate(indices) if any(support & (1 << j) for j in ids)]
            packed = [j for i in active for j in indices[i]]
            local_forms = [sum(((f >> site) & 1) << idx for idx, site in enumerate(packed)) for f in forms]
            local_vec, local_ok = tensor(active)
            energy, mass, blocks = projector_test(n, forms, bad, vector, t, allowed)
            local_energy, local_mass, _ = projector_test(len(packed), local_forms, bad, local_vec, t, local_ok)
            spectator_norm = prod(norm2[i] for i in range(len(specs)) if i not in active)
            assert energy == local_energy * spectator_norm
            assert mass == local_mass * spectator_norm

            tails = Q(0)
            for i in active:
                width, cutoff, _ = specs[i]
                if cutoff == width:
                    continue
                moved = sum(bool(support & (1 << j)) for j in indices[i])
                tail = sum(v*v for s, v in enumerate(factors[i]) if s.bit_count() > cutoff - moved)
                tails += tail * prod(v for j, v in enumerate(norm2) if j != i)
            assert mass <= tails
            if name == 'guarded mixed':
                assert set(active) == {0, 1, 2} and energy == 0 and mass > 0 and blocks['interior'] > 0
                counts['unaffected mixed tests'] += 1
            else:
                assert energy > 0 and blocks['energetic boundary'] > 0
            if name == 'A-B edge':
                assert set(active) == {1, 2} and blocks['interior'] > 0 and blocks['energetic boundary'] > 0
                counts['positive mixed tests'] += 1
                counts['mixed interior blocks'] += blocks['interior']
            counts['factored energy and boundary masses'] += 1
            counts['energetic boundary blocks'] += blocks['energetic boundary']
    return counts


def deterministic_layer_control():
    # With three layers on six sites the expected count of repeated pairs of
    # triples is 3/5. A repeated pair is a two-row set in a three-site set.
    from itertools import combinations
    from math import comb

    layers = [[], [], []]
    sites = set(range(6))
    subsets = [set(w) for w in combinations(range(6), 3)]
    positions = [(layer, row) for layer in range(3) for row in range(2)]
    pairs = list(combinations(positions, 2))

    def expected():
        total = Q(0)
        for first, second in pairs:
            for w in subsets:
                probability = Q(1)
                for layer, assigned in enumerate(layers):
                    selected = {p for candidate, row in (first, second) if candidate == layer
                                for p in range(3*row, 3*row+3)}
                    if any(v not in w for p, v in enumerate(assigned) if p in selected):
                        probability = Q(0)
                        break
                    unfilled = sum(p >= len(assigned) for p in selected)
                    hits = len(w.difference(assigned))
                    if unfilled > hits:
                        probability = Q(0)
                        break
                    probability *= Q(comb(hits, unfilled), comb(6-len(assigned), unfilled))
                total += probability
        return total

    last = expected()
    assert last == Q(3, 5)
    steps = 0
    for assigned in layers:
        while len(assigned) != 6:
            values = []
            for v in sorted(sites.difference(assigned)):
                assigned.append(v)
                values.append((expected(), v))
                assigned.pop()
            assert sum(cost for cost, _ in values) == len(values)*last
            last, chosen = min(values)
            assigned.append(chosen)
            steps += 1
    assert last == 0
    triples = [frozenset(a[start:start+3]) for a in layers for start in (0, 3)]
    assert len(set(triples)) == 6
    return steps


def main():
    old_words, extensions = guarded_controls()
    rounds, increases = clone_controls()
    tensor = tensor_controls()
    print(f"{old_words} guarded optima at fixed old words, {extensions} exhaustive private extensions")
    print(f"{rounds} paired-cluster roundings, {increases} strict external-loss increases paid by consistency")
    print(dict(tensor))
    print(f"{deterministic_layer_control()} exact conditional-expectation layer choices")


if __name__ == "__main__":
    main()
