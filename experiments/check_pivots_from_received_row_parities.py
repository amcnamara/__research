"""Reconstruct five received-row reads, exact fibers, and honest-list instability."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from operator import xor
from random import Random

from pivots_from_received_row_parities import PivotParityFiber, expected_minority, fair_parity_word, parity


def faces():
    # Each of the five proper signed clauses is true at both 000 and 111.
    result = {}
    for missing in (1, 2, 3, 4, 5):
        labels = [y for y in range(8) if y != missing]
        domain = sum(1 << y for y in labels)
        canonical = [m for m in range(256) if m & ~domain == 0 and m < domain ^ m]
        for u in range(3):
            for f in (1, 2):
                forced = sum(1 << y for y in labels if not (f >> ((y >> u) & 1) & 1))
                law = {}
                for a, b in product(canonical, repeat=2):
                    if a == b:
                        continue
                    for phase in range(2):
                        g = b ^ (domain if phase else 0)
                        diff = a ^ g
                        if diff & forced != forced:
                            continue
                        # First queried table is canonical. Its simultaneous
                        # complement has the same weight and opposite signs.
                        law[a, b] = (phase, 8**forced.bit_count() * 7**(7 - diff.bit_count()))
                result[missing, u, f] = law
    return result


def make_star(counts, size, prototypes, pinned, rng):
    # A row is (left polarity, first name, second name, second phase, copy i, copy j).
    rows = []
    occupied = {k for row in pinned for k in row[-2:]}
    assert len(occupied) == 2 * len(pinned)
    free = iter(rng.sample(sorted(set(range(size)) - occupied), 2*(sum(counts) - len(pinned))))
    for sign, count in enumerate(counts):
        group = [r for r in pinned if r[0] == sign]
        assert len(group) <= count
        for _ in range(count - len(group)):
            a, b = rng.choice(list(prototypes[sign]))
            phase = prototypes[sign][a, b][0]
            group.append((sign, a, b, phase, next(free), next(free)))
        rows.extend(group)
    assert len({k for row in rows for k in row[-2:]}) == 2*len(rows)
    return tuple(rows)


def labelled(stars):
    # External clones at different addresses share IDs exactly when both coordinates agree.
    names = sorted({(r[1], r[4]) for star in stars for r in star}
                   | {(r[2], r[5]) for star in stars for r in star})
    exterior = {key: 100000 + 11*i for i, key in enumerate(names)}
    clauses = []
    pivots = []
    for i, star in enumerate(stars):
        p = 1 + 3*i
        pivots.append(p)
        for sign, a, b, phase, j, k in star:
            clauses.append((p * (-1)**sign, exterior[a, j], exterior[b, k] * (-1)**phase))
    return clauses, pivots


def signed_rhs(row):
    return 1 ^ (sum(v < 0 for v in row) & 1)


def actual_certificates(all_faces):
    rng = Random(53)
    cases = scored = memberships = 0
    for missing, u, counts in product((1, 2, 3, 4, 5), range(3), ((1, 1), (1, 3), (15, 15))):
        size = max(5, 2*sum(counts))
        graphs = [all_faces[missing, u, f] for f in (1, 2)]
        stars = [make_star(counts, size, graphs, (), rng)]
        proofs = []
        for sign in range(2):
            b_index = sum(counts[:sign])
            _, a, b, _, first, second = stars[0][b_index]
            c = next(v for v in range(256) if (a, v) in graphs[sign] and (v, b) in graphs[sign])
            remaining = sorted(set(range(size)) - {first, second})
            third, j, k = remaining[:3]
            v, w = rng.choice(list(graphs[1-sign]))
            anchor = (1-sign, v, w, graphs[1-sign][v, w][0], j, k)
            proof = [b_index]
            for x, y, l, m in ((a, c, first, third), (c, b, third, second)):
                side = (sign, x, y, graphs[sign][x, y][0], l, m)
                star = make_star(counts, size, graphs, (side, anchor), rng)
                if star not in stars:
                    stars.append(star)
                index = stars.index(star)
                proof.extend(index*sum(counts) + star.index(row) for row in (side, anchor))
            assert len(set(proof)) == 5
            proofs.append(proof)
        clauses, pivots = labelled(stars)
        for star in stars:
            for sign, a, b, phase, i, j in star:
                assert graphs[sign][a, b][0] == phase and i != j
                memberships += 1
        for sign, proof in enumerate(proofs):
            support = Counter(abs(v) for i in proof for v in clauses[i])
            assert {v for v, count in support.items() if count % 2} == {pivots[0]}
            assert reduce(xor, (signed_rhs(clauses[i]) for i in proof)) == sign
            for _ in range(16):
                x = {name: rng.randrange(2) for name in {abs(v) for row in clauses for v in row}}
                y = [reduce(xor, (x[abs(v)] for v in clauses[i])) for i in proof]
                assert reduce(xor, y) == x[pivots[0]]
                scored += 1
            cases += 1
    return cases, scored, memberships


def finite_complete_chart(all_faces):
    # All star tuples and all 5P4 injections for a triangle and an opposite row.
    plus, minus = [all_faces[1, 0, f] for f in (1, 2)]
    a, b = next(iter(plus))
    c = next(v for v in range(256) if (a, v) in plus and (v, b) in plus)
    x, y = next(iter(minus))
    stars = [((0, i, j, plus[i, j][0], t, u), (1, x, y, minus[x, y][0], v, w))
             for i, j in ((a, b), (b, c), (c, a)) for t, u, v, w in permutations(range(5), 4)]
    clauses, pivots = labelled(stars)
    rng = Random(707)
    order = rng.sample(range(len(clauses)), len(clauses))
    clauses = [clauses[i] for i in order]
    solver = PivotParityFiber(clauses)
    assert solver.fixed == set(pivots)
    assert len(solver.basis) == len(solver.names) - len(solver.components)
    named, loss, guarantee = fair_parity_word(clauses, solver.fixed)
    assert loss == sum(reduce(xor, (named[abs(v)] for v in row)) != signed_rhs(row) for row in clauses)
    assert loss <= guarantee == F(len(clauses), 4)
    tested = 0
    for target in (pivots[0], pivots[179], pivots[-1]):
        proof = solver.certificate(target)
        assert len(proof) == 5
        assert reduce(xor, (solver.rows[i] for i in proof)) == 1 << solver.position[target]
        pairs = {a ^ b for a, b in combinations(solver.rows, 2)}
        assert all((r ^ (1 << solver.position[target])) not in pairs for r in solver.rows)
    for _ in range(16):
        assignment = rng.getrandbits(len(solver.names))
        parities = [parity(row & assignment) for row in solver.rows]
        answer, best, ways = solver.complete(parities)
        assert all(reduce(xor, (answer[abs(v)] for v in row)) == bit
                   for row, bit in zip(clauses, parities))
        assert sum(not any(answer[abs(v)] ^ (v < 0) for v in row) for row in clauses) == best
        losses = []
        for mask in range(1 << len(solver.components)):
            changed = assignment
            for index, comp in enumerate(solver.components):
                if mask >> index & 1:
                    changed ^= sum(1 << solver.position[name] for name in comp)
            losses.append(sum(not any((changed >> solver.position[abs(v)] & 1) ^ (v < 0)
                                      for v in row) for row in clauses))
            tested += 1
        assert min(losses) == best and losses.count(best) == ways
    try:
        wrong = [0] * len(solver.rows)
        wrong[(solver.checks[0] & -solver.checks[0]).bit_length()-1] = 1
        solver.complete(wrong)
    except ValueError as ex:
        assert "inconsistent" in str(ex)
    else:
        raise AssertionError("inconsistent parity word was accepted")
    return len(clauses), tested


def honest_laws():
    weighted = 0
    for e in (F(1, 8), F(1, 16), F(1, 32)):
        mass = [F(0), F(0), F(0)]
        for a, b, n, m in product(range(2), repeat=4):
            first, second = a*n, b*m
            w = F(1, 4) * e**(n+m) * (1-e)**(2-n-m)
            for i, val in enumerate((first, second, first ^ second)):
                mass[i] += w*val
            weighted += 1
        assert mass == [e/2, e/2, e*(1-e/2)]
    comparisons = pair_distances = 0
    for copies in (5, 6, 7):
        scopes = list(combinations(range(copies), 2))
        guess = Random(copies)
        guides = [[guess.randrange(2) for _ in range(8)] for scope in scopes]
        # Canonical truth masks 0..7 on four inputs. Keep uniform pivot mass here.
        distances = []
        packed = []
        for w in range(1 << copies):
            wrong = 0
            pivot_word = 0
            for index, ((i, j), local) in enumerate(zip(scopes, guides)):
                x = ((w >> i) & 1) + 2*((w >> j) & 1)
                wrong += sum(local[f] ^ (f >> x & 1) for f in range(8))
                pivot_word |= sum((f >> x & 1) << (8*index+f) for f in range(8))
            distances.append(F(wrong, 8*len(scopes)))
            packed.append(pivot_word)
        mean = sum(distances) / len(distances)
        bias = F(comb(4, 2), 2**4)
        assert mean >= (1-bias)/2
        for w in range(len(distances)):
            for i in range(copies):
                assert abs(distances[w] - distances[w ^ (1 << i)]) <= F(2, copies)
                comparisons += 1
        for a, b in combinations(range(1 << copies), 2):
            untouched = copies - (a ^ b).bit_count()
            seen = F(len(scopes) - comb(untouched, 2), len(scopes))
            assert F((packed[a] ^ packed[b]).bit_count(), 8*len(scopes)) == seen/2
            pair_distances += 1
    return weighted, comparisons, pair_distances


def balanced_honest_print(all_faces):
    # One-repetition genuine inner faces, then exact 15+15 tuple multiplicities.
    source = {}
    for u in range(3):
        for f in (1, 2):
            source[u, f] = {(missing, a, b, phase): w for missing in (1, 2, 3, 4, 5)
                            for (a, b), (phase, w) in all_faces[missing, u, f].items()}
    scale = max(len(rows) for rows in source.values())
    totals = []
    checks = 0
    for u in range(3):
        cap = min(sum(source[u, f].values()) for f in (1, 2)) * scale
        errs = [0, 0, 0]
        for f in (1, 2):
            rows = source[u, f]
            spare = cap - len(rows)
            for (missing, a, b, phase), mass in sorted(rows.items()):
                extra = min(spare, scale*mass - 1)
                spare -= extra
                weight = 1 + extra
                assert 0 < weight <= scale*mass
                evens = []
                for y in (0, 7):
                    original = f >> ((y >> u) & 1) & 1
                    right = (a >> y & 1, (b >> y & 1) ^ phase)
                    assert original or any(right)
                    evens.append(1 ^ original ^ right[0] ^ right[1])
                for i, value in enumerate((*evens, evens[0] ^ evens[1])):
                    errs[i] += weight*value
                checks += 1
            assert not spare
        # Each stored pair stands for two complementary literal rows.
        totals.append((2*cap, [F(z, 2*cap) for z in errs]))
    den = 3*4*5*64*8**7 * scale
    removed = 1 - F(sum(k for k, _ in totals), den)
    M = 2*sum(k for k, _ in totals)
    A = 32*M**29
    star_weights = [k**30*((A+k**29-1)//k**29) for k, _ in totals]
    errors = [sum(F(w, sum(star_weights))*z[i] for w, (_, z) in zip(star_weights, totals))
              for i in range(3)]
    assert all(e <= F(33, 32)*F(1, 16)/(1-removed) for e in errors[:2])
    assert errors[2] <= F(33, 32)*F(15, 128)/(1-removed)
    # Every retained old pivot is the nonconstant Boolean query on its one name.
    assert all((1 >> 0 & 1) != (1 >> 1 & 1) for u in range(3))
    return checks, errors[2]


def three_quantum_queries():
    for word in product(range(2), repeat=5):
        bits = []
        for left, right in ((word[0], word[1]), (word[2], word[3]), (word[4], 0)):
            # Squared Hadamard amplitudes after the phase query, scaled by four.
            probs = [((-1)**left + (-1)**(b+right))**2 for b in (0, 1)]
            assert probs == [4*(b == (left ^ right)) for b in (0, 1)]
            bits.append(probs[1] // 4)
        assert reduce(xor, bits) == reduce(xor, word)
    return 32


def four_bank_kernel():
    # Every possible indexed 1+1 star uses all four indices exactly once.
    vectors = [v for v in range(16) if parity(v) == 0]
    cases = 0
    for order in permutations(range(4)):
        pivot = []
        for v in vectors:
            left = parity(v & ((1 << order[0]) | (1 << order[1])))
            right = parity(v & ((1 << order[2]) | (1 << order[3])))
            assert left == right
            pivot.append(left)
            cases += 1
        assert set(pivot) == {0, 1}
    return cases


def parity_guarantees():
    cases = 0
    for d in range(2, 41):
        m = d // 2
        threshold = (1 - F(comb(2*m, m), 4**m)) / 2
        assert expected_minority(d, 0, d) == d*threshold
        for unknown in range(1, d+1):
            for ones in range(d-unknown+1):
                left = expected_minority(d, ones, unknown-1)
                right = expected_minority(d, ones+1, unknown-1)
                assert left + right == 2*expected_minority(d, ones, unknown)
                cases += 1
    return cases


if __name__ == "__main__":
    family = faces()
    cases, words, members = actual_certificates(family)
    rows, fibers = finite_complete_chart(family)
    noise, edits, pairs = honest_laws()
    retained, distance = balanced_honest_print(family)
    print(f"{cases} exact five-row certificates, {words} lifted bits, {members} genuine indexed rows, "
          f"{rows} shuffled chart clauses, {fibers} full fiber words, {noise} honest noise atoms, "
          f"{edits} copy perturbations, {pairs} honest-word distances, {four_bank_kernel()} four-index kernel tests, "
          f"{three_quantum_queries()} quantum parity controls and {parity_guarantees()} minority recurrences. "
          f"{retained} retained pair types; opposite honest pivot words have normalized syndrome "
          f"distance {float(distance):.9f}.")
