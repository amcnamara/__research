"""Exact finite controls for Gaussian displacement, conditioning and interval switches."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from boundary_spin_word import determinant, matrix, walsh_in_place


def sites(mask, size):
    return [i for i in range(size) if mask >> i & 1]


def pack(values, slots):
    return sum(((values >> j) & 1) << i for j, i in enumerate(slots))


def occupations(kernel):
    n = len(kernel)

    @lru_cache(None)
    def value(mask):
        if not mask:
            return 1
        if mask.bit_count() % 2:
            return 0
        i, *tail = sites(mask, n)
        return sum((-1)**j * kernel[i][v] * value(mask ^ (1 << i) ^ (1 << v))
                   for j, v in enumerate(tail))
    return [value(mask) for mask in range(1 << n)]


def check_interleaving():
    core_size, extra_size = 3, 4
    n = core_size + extra_size
    core = matrix(core_size, lambda i, j: i + 2*j - 1)
    auxiliary = matrix(extra_size, lambda i, j: (i+2)*(j+1) % 7 - 3)
    core_amplitudes = occupations(core)
    walsh_in_place(core_amplitudes, core_size)
    aux_weights = [v*v for v in occupations(auxiliary)]
    checks = 0
    for keep in combinations(range(n), core_size):
        rest = [i for i in range(n) if i not in keep]

        def entry(i, j):
            if i in keep and j in keep:
                return core[keep.index(i)][keep.index(j)]
            if i in rest and j in rest:
                return auxiliary[rest.index(i)][rest.index(j)]
            return 0

        amplitudes = occupations(matrix(n, entry))
        walsh_in_place(amplitudes, n)
        for word in range(1 << core_size):
            direct = sum(amplitudes[pack(word, keep) | pack(hidden, rest)]**2
                         for hidden in range(1 << extra_size))
            mixture = 0
            for occ, weight in enumerate(aux_weights):
                signs = sum((sum(rest[j] < site for j in sites(occ, extra_size)) % 2) << k
                            for k, site in enumerate(keep))
                mixture += weight * core_amplitudes[word ^ signs]**2
            assert direct == (1 << extra_size) * mixture
            checks += 1
    return checks


def apply_x_majorana(state, site):
    # Jordan-Wigner string followed by X on this site.
    before = (1 << site) - 1
    return [(-1)**((mask & before).bit_count()) * state[mask ^ (1 << site)]
            for mask in range(len(state))]


def check_coherent_degree():
    n = 8
    retained = [0, 2, 3, 5, 6, 7]
    extras = [1, 4]
    base = [0]*(1 << n)
    base[0] = 2
    base[sum(1 << site for site in extras)] = 3
    checked = 0
    for scale in (-2, 1, 3):
        state = base[:]
        for coefficient, a, b in [(1, 0, 2), (scale, 3, 5), (2, 6, 7), (-1, 1, 6)]:
            term = apply_x_majorana(apply_x_majorana(base, b), a)
            state = [x + coefficient*y for x, y in zip(state, term)]
        walsh_in_place(state, n)
        marginal = [sum(state[pack(word, retained) | pack(occ, extras)]**2
                        for occ in range(4)) for word in range(1 << len(retained))]
        walsh_in_place(marginal, len(retained))
        assert any(x for mask, x in enumerate(marginal) if mask.bit_count() == 4)
        for mask, x in enumerate(marginal):
            if mask.bit_count() > 4 or mask.bit_count() % 2:
                assert x == 0
                checked += 1
    return checked


def rref(rows, width):
    rows = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    for j in range(width):
        start = len(pivots)
        pivot = next((i for i in range(start, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[start], rows[pivot] = rows[pivot], rows[start]
        scale = rows[start][j]
        rows[start] = [x/scale for x in rows[start]]
        for i in range(len(rows)):
            if i != start and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [x-scale*y for x, y in zip(rows[i], rows[start])]
        pivots.append(j)
    return rows[:len(pivots)], pivots


def conditioned_plane(orbitals, keep, occ):
    width = len(orbitals)
    constraints = [[orb[i] for orb in orbitals] for i in occ]
    rows, pivots = rref(constraints, width)
    image = []
    for free in range(width):
        if free in pivots:
            continue
        image.append([orbitals[free][i] - sum(rows[k][free]*orbitals[p][i]
                                              for k, p in enumerate(pivots)) for i in keep])
    return rref(image, len(keep))[0]


def overlap_distance(a, b, n):
    jointly, _ = rref(a+b, n)
    return 2*len(jointly) - len(a) - len(b)


def plucker_amplitude(orbitals, selected):
    if len(selected) != len(orbitals):
        return 0
    return determinant([[orb[i] for i in selected] for orb in orbitals])


def check_conditioning():
    size = 6
    keep, discard = [0, 2, 5], [1, 3, 4]
    # Include sparse orbitals to exercise zero-baseline branches.
    for_vector = [1, 2, 0, -2, 0, 1]
    length = sum(x*x for x in for_vector)
    basis = [[length*int(i == j)-2*for_vector[i]*for_vector[j]
              for j in range(size)] for i in range(size)]
    n = len(keep)
    checks = zero = minors = 0
    for obs in range(1 << len(discard)):
        occ = [discard[i] for i in sites(obs, len(discard))]
        planes, surviving = [], []
        for mask in range(1 << size):
            u = [basis[i] for i in sites(mask, size)]
            phi = conditioned_plane(u, keep, occ)
            direct, expected = [], []
            for word in range(1 << n):
                local = sites(word, n)
                selected = [keep[i] for i in local]
                direct.append(plucker_amplitude(u, sorted(selected+occ)))
                sign = (-1)**sum(j < i for j in occ for i in selected)
                expected.append(sign * plucker_amplitude(phi, local))
            if any(direct):
                i = next(i for i, a in enumerate(direct) if a)
                assert expected[i]
                assert all(a*expected[i] == b*direct[i] for a, b in zip(direct, expected))
                minors += len(direct)
            planes.append(phi)
            surviving.append(any(direct))
        for center, trial in product(range(1 << size), repeat=2):
            if not surviving[trial] or (center ^ trial).bit_count() > 2:
                continue
            assert overlap_distance(planes[center], planes[trial], n) <= (center ^ trial).bit_count()
            checks += 1
            zero += not surviving[center]
    assert zero and minors
    return checks, zero, minors


def check_rotations_and_shift():
    counts = 0
    for weights in product((0, Fraction(1, 3), 1, 3), repeat=3):
        probabilities = [Fraction(k*k, 1+k*k) for k in weights]
        differences = []
        for p in probabilities:
            cosine = 1-2*p
            differences.append(2*((1-cosine)**2 + 1-cosine**2))
        mass = [Fraction(1)]
        for p in probabilities:
            mass = [x*(1-p)+y*p for x, y in zip(mass+[0], [0]+mass)]
        assert sum(mass) == 1 and sum(j*v for j, v in enumerate(mass)) == sum(differences)/8
        counts += 1
    shifts = 0
    for n in range(3, 9):
        k = matrix(n, lambda i, j: 1)
        shift = [[int(i == 0 and j == n-1)-int(i == j+1)
                  for j in range(n)] for i in range(n)]
        assert all(sum(shift[i][l]*(int(l == j)-k[l][j]) for l in range(n)) == int(i == j)+k[i][j]
                   for i, j in product(range(n), repeat=2))
        for s in product((-1, 1), repeat=n):
            discrepancy = sum((shift[i][j]*s[j] - s[i]*shift[j][i])**2
                              for i, j in product(range(n), repeat=2))
            assert discrepancy == 2*n
            shifts += 1
    return counts, shifts


def check_reference_completion():
    # Work with literal truth values. The common outer reference is zero.
    bits = tuple(product((0, 1), repeat=3))
    def nae_loss(triple):
        return int(len(set(triple)) == 1)
    def split(truth, reference):
        a, b, c = truth
        return min((((a, b, h), (1-h, c, reference)) for h in (0, 1)),
                   key=lambda tests: sum(map(nae_loss, tests)))

    def outer_loss(triple):
        a, b, c = triple
        # Padding uses true fresh bits; old-pair signs on these six ORs are arbitrary.
        ordinary = [(a, b, c), (1-a, 1-b, 1-c)]
        for x, y in combinations(triple, 2):
            ordinary.extend(((x, 1-y, 1), (1-x, y, 1)))
        return sum(sum(map(nae_loss, split(clause, 0))) for clause in ordinary)
    lifted = {triple: outer_loss(triple) for triple in bits}
    assert all(lifted[triple] == nae_loss(triple) for triple in bits)

    checks = 0
    for signs, word, reference in product(bits, bits, (0, 1)):
        literals = tuple(x ^ neg ^ reference for x, neg in zip(word, signs))
        total = 0
        for context in range(6):
            for forbidden in bits:
                if sum(forbidden) % 2 == int(context == 5):
                    continue
                a, b, c, d, e, f = literals + forbidden  # square bits are all zero
                h1, h2, h3 = int(not (a or b)), int(not (a or b or c)), int(not (a or b or c or d))
                chain = ((a,b,h1), (1-h1,c,h2), (1-h2,d,h3), (1-h3,e,f))
                for clause in chain:
                    for test in split(clause, 0):
                        total += lifted[tuple(v ^ reference for v in test)]
        assert total == int(not any(literals))
        checks += 1
    # Directly check the decoded old law on a biased-pair core with a disjoint reference block.
    core = matrix(3, lambda i, j: i-j+2)
    combined = matrix(7, lambda i, j: core[i][j] if j < 3 else int(i >= 3))
    original, composed = occupations(core), occupations(combined)
    walsh_in_place(original, 3)
    walsh_in_place(composed, 7)
    counts = [0]*8
    for idx, value in enumerate(composed):
        x, ref = idx % 8, idx >> 3
        if value:
            assert ref in (0, 15)
            counts[x ^ (7 if ref else 0)] += value**2
    assert all(counts[x]*sum(t*t for t in original) == original[x]**2*sum(counts) for x in range(8))
    return checks, len(counts)


if __name__ == '__main__':
    print('interleaved marginal entries, coherent zero moments, conditioned distances, zero-reference branches, signed minors, paired distributions, shift signings, full reference completions, decoded word masses:',
          check_interleaving(), check_coherent_degree(), *check_conditioning(), *check_rotations_and_shift(), *check_reference_completion())
