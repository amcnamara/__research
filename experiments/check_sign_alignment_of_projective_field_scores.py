"""Exhaust the projective scores of the literal four-name, tree and joined prints."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from check_field_score_support_after_separating_variables import evaluations, truth_vector
from product_witness_field_queries import projective_point, witness_score
from projective_score_support_on_clause_forests import forest_support
from sign_alignment_of_projective_field_scores import chain_transfer
from weak_literal_advice import Field


STATES = ((1, 0), (0, 1), (1, 1))


def tree(flipped):
    return ((1, 2, 3), (1, 4, 5), (2, 6, 7), (-3 if flipped else 3, 8, 9))


def truth_bits(n, rows):
    all_words = (1 << (1 << n))-1
    sites = [(all_words//((1 << (1 << i))+1)) << (1 << i) for i in range(n)]
    truth = all_words
    for row in rows:
        allowed = 0
        for literal in row:
            column = sites[abs(literal)-1]
            allowed |= column if literal > 0 else all_words ^ column
        truth &= allowed
    return truth


def binary_activity_bits(n, truth):
    """One bit per projective point in each coordinate, in pin-0/pin-1/sum order."""
    if not n:
        return truth
    half = 1 << (n-1)
    stride = 3**(n-1)
    low = binary_activity_bits(n-1, truth & ((1 << half)-1))
    high = binary_activity_bits(n-1, truth >> half)
    return low | (high << stride) | ((low ^ high) << (2*stride))


def four_name():
    checks = 0
    for modulus in (3, 7, 11, 19, 37):
        field = Field(modulus)
        q, K = field.q, field.q+1
        points = [projective_point(i, field) for i in range(K)]
        counts = []
        for flipped in (False, True):
            rows = ((1,2,3), (-1 if flipped else 1,2,4))
            values = truth_vector(4, rows)
            words = [i for i, v in enumerate(values) if v]
            ranks = Counter()
            for x, y in product(points, repeat=2):
                a, b, c, d = (witness_score(field, words, (x,y,z,w))
                              for z, w in product(STATES[:2], repeat=2))
                det = field.table[a][d] ^ field.table[b][c]
                ranks[2 if det else int(bool(a or b or c or d))] += 1
                checks += 1
            pred = (1,3*q,q*(q-1)) if flipped else (2,3*q-2,q*q-q+1)
            assert tuple(ranks[j] for j in range(3)) == pred
            exact = ranks[1]*q*q + ranks[2]*q*K
            all_values = evaluations(field, values)
            assert exact == len(all_values)-all_values.count(0)
            if q <= 4:
                assert all(witness_score(field, words, a) == z for a, z
                           in zip(product(points, repeat=4), all_values, strict=True))
            counts.append(exact)
        assert counts[1]-counts[0] == q*(q-1)
    return checks


def literal_tree():
    counts = []
    rng = Random(11167)
    for modulus, expected in ((3,(3014,3086)), (7,(875036,876764))):
        field = Field(modulus)
        K = field.q+1
        points = [projective_point(i, field) for i in range(K)]
        for flipped in (False, True):
            val = truth_vector(9, tree(flipped))
            words = [i for i, bit in enumerate(val) if bit]
            bit_table = truth_bits(9, tree(flipped))
            assert bit_table == sum(1 << i for i in words)
            assert len(words) == (307 if flipped else 316)
            full = evaluations(field, val)
            nonzero = len(full)-full.count(0)
            assert nonzero == expected[flipped]
            if field.q == 2:
                assert binary_activity_bits(9, bit_table).bit_count() == nonzero
            for _ in range(96):
                addr = tuple(rng.randrange(K) for _ in range(9))
                j = sum(x*K**(8-i) for i, x in enumerate(addr))
                assert full[j] == witness_score(field, words, tuple(points[x] for x in addr))
            counts.append((K**9, nonzero))
    return counts


def tree_difference():
    """After the two outer leaves, a branch is uniform on P^1 with two extra pin masses."""
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27, 32, 121):
        both = q*q-q+1
        pin0 = q*(2*q-1)
        pin1 = q*(q-1)
        # The three-variable OR with its last input fixed has a rank-one
        # or a rank-two restriction. The rank-two matrix vanishes at 00.
        rank_one = (q*both+pin0+pin1)**2
        rank_two = both*both*q*(q+1)+2*both*q*(pin0+pin1)+(pin0+pin1)**2-pin0**2
        weighted_difference = (pin0-pin1)*(rank_one-rank_two)
        actual = (q+1)**9 * (forest_support(9, tree(True), q)-forest_support(9, tree(False), q))
        assert actual == weighted_difference == -q**3*(q-1)*(q**3-5*q*q+2*q-1)


def no_failed_pin_controls():
    inner = [v for v in range(1, 10) if v not in (4, 6)]
    matrices = []
    for flipped in (False, True):
        matrix = [[0]*3 for _ in range(3)]
        rows = tree(flipped)
        for pins in product(range(3), repeat=9):
            # Pin 2 leaves the variable free, so each of its literals survives.
            if all(any(pins[abs(lit)-1] != int(lit < 0) for lit in row) for row in rows):
                matrix[pins[3]][pins[5]] += 1
        assert max(map(max, matrix)) <= 3**len(inner)
        matrices.append(matrix)
    aligned, switched = matrices
    assert aligned == [[1632,1824,1824],[1824,2034,2034],[1824,2034,2034]]
    assert switched == [[1628,1818,1818],[1818,2025,2025],[1818,2025,2025]]
    assert min(Fraction(x,y) for a,b in zip(aligned,switched) for x,y in zip(a,b)) == Fraction(408,407)
    return [sum(map(sum, matrix)) for matrix in matrices]


def direct_transfer(flipped, left, right):
    """Condition both ports in the actual nine-site tensor before applying any fields."""
    n = 9
    inner = [v for v in range(1, n+1) if v not in (left, right)]
    table = truth_bits(n, tree(flipped))
    blocks = []
    for a, b in product(range(2), repeat=2):
        truth = 0
        for y in range(1 << len(inner)):
            word = (a << (left-1)) | (b << (right-1))
            word |= sum(((y >> j) & 1) << (site-1) for j, site in enumerate(inner))
            truth |= ((table >> word) & 1) << y
        blocks.append(binary_activity_bits(len(inner), truth))
    result = []
    for old in STATES:
        counts = [0, 0, 0]
        for point in STATES:
            z0, z1 = (a*b for a, b in zip(old, point))
            low = (blocks[0] if z0 else 0) ^ (blocks[2] if z1 else 0)
            high = (blocks[1] if z0 else 0) ^ (blocks[3] if z1 else 0)
            counts[0] += (low & ~high).bit_count()
            counts[1] += (high & ~low).bit_count()
            counts[2] += (low & high).bit_count()
        result.append(tuple(counts))
    return tuple(result)


def joined(scopes, next_scopes, left, right):
    remap = {v: j+10 for j, v in enumerate(v for v in range(1, 10) if v != left)}
    remap[left] = right
    return scopes+tuple(tuple((1 if a > 0 else -1)*remap[abs(a)] for a in row)
                        for row in next_scopes)


def chain_controls():
    checked = 0
    sizes = []
    for left, right in ((4,6), (6,4), (1,2), (4,5), (3,8), (9,1)):
        matrices = []
        for flipped in (False, True):
            M = direct_transfer(flipped, left, right)
            assert M == chain_transfer(flipped, left, right)
            assert 2*sum(M[2]) == (3086 if flipped else 3014)
            matrices.append(M)
            checked += 1
        if (left, right) == (4, 6):
            assert matrices == [((426,198,642),(348,196,492),(471,241,795)),
                                ((482,206,602),(364,180,444),(555,253,735))]
            for f, matrix in enumerate(matrices):
                row_sums = [sum(row) for row in matrix]
                square = tuple(sum(a*b for a,b in zip(row, row_sums)) for row in matrix)
                assert square == ((1754194,1332492,2100019) if f else (1711938,1385068,2044027))
                cubic = [sum(a*b for a,b in zip(row, square)) for row in matrix]
                assert all(c > 1358*x if f else c < 1353*x for c,x in zip(cubic, square))
        if (left, right) not in ((4,6), (4,5)):
            continue
        for f, g in product((False, True), repeat=2):
            rows = joined(tree(f), tree(g), left, right)
            assert len({abs(a) for row in rows for a in row}) == 17
            observed = binary_activity_bits(17, truth_bits(17, rows)).bit_count()
            expected = 2*sum(matrices[f][2][i]*sum(matrices[g][i]) for i in range(3))
            assert observed == expected
            sizes.append(observed)
    return checked, sizes


def prime_evaluations(p, data):
    if len(data) == 1:
        return data
    low = prime_evaluations(p, data[::2])
    high = prime_evaluations(p, data[1::2])
    return bytes((a+z*b) % p for z in range(p) for a,b in zip(low, high)) + high


def forest_checks():
    cases = [(0, ()), (2, ((),)), (4, ()), (4, ((1,1),(-1,2))),
             (4, ((1,-1,3),(-2,-2,4))), (6, ((1,2,-3),(-3,4),(5,),(-5,))),
             (7, ((1,2,-3,4),(-2,5),(3,-6))), (6, ((-3,5),(2,6),(-3,4))),
             (4, ((3,-1),(2,1))), (2, ((1,), (1,), (-2,)))]
    rng = Random(5528)
    for _ in range(12):
        rows = [(1,2,3), (1,4,5), (3,6)]
        cases.append((6, tuple(tuple(a if rng.randrange(2) else -a for a in row) for row in rows)))
    total = counts = 0
    for n, rows in cases:
        data = truth_vector(n, rows)
        for q in (2, 3, 4, 5):
            vals = evaluations(Field(7), data) if q == 4 else prime_evaluations(q, data)
            got = forest_support(n, rows, q)
            assert got == Fraction(len(vals)-vals.count(0), len(vals))
            total += len(vals)
            counts += 1
    return counts, total


def tall_chain():
    matrices = [direct_transfer(f, 4, 6) for f in (False, True)]
    outcomes = []
    for size in (1, 3, 32, 128):
        previous = None
        top = 0
        rows = []
        multiplicities = (0, 0, 1)
        for i in range(size):
            flipped = bool(i % 3)
            names = {}
            for v in range(1, 10):
                if v == 4 and previous is not None:
                    names[v] = previous
                else:
                    top += 1
                    names[v] = top
            previous = names[6]
            rows.extend(tuple((1 if a > 0 else -1)*names[abs(a)] for a in row) for row in tree(flipped))
            M = matrices[flipped]
            multiplicities = tuple(sum(multiplicities[h]*M[h][j] for h in range(3)) for j in range(3))
        assert top == 8*size+1
        exact = Fraction(2*sum(multiplicities), 3**top)
        assert forest_support(top, rows, 2) == exact
        outcomes.append((size, top, exact.numerator.bit_length()))
    return outcomes


def linear_minimality():
    """Every second or third row of a connected linear system can meet the existing names."""
    types = [((0,1,2),)]
    summary = []
    for m in (2, 3, 4):
        found = {}
        # Vertex names are determined up to permutation by their row membership lists.
        for scopes in types:
            n = max(map(max, scopes))+1
            for old_count in (1,2,3):
                for old in combinations(range(n), old_count):
                    row = old+tuple(range(n,n+3-old_count))
                    if any(len(set(old)&set(t)) > 1 for t in scopes):
                        continue
                    new = scopes+(row,)
                    sites = range(max(map(max,new))+1)
                    key = min(tuple(sorted(tuple(i for i in range(m) if v in new[p[i]])
                                           for v in sites)) for p in permutations(range(m)))
                    found.setdefault(key,new)
        types = list(found.values())
        checked = 0
        for scopes in types:
            n = max(map(max, scopes))+1
            if m == 4 and n >= 9:
                continue
            options = []
            seen = set()
            for t in scopes:
                options.append([tuple((-1 if bit else 1)*(v+1) for v, bit in zip(t, local))
                                for local in product((0,1), repeat=3)
                                if all(not bit or v in seen for v, bit in zip(t, local))])
                seen.update(t)
            unsigned = None
            for rows in product(*options):
                support = binary_activity_bits(n, truth_bits(n, rows)).bit_count()
                if unsigned is None:
                    unsigned = support
                assert support <= unsigned
                checked += 1
        summary.append((len(types), checked))
    return summary


if __name__ == "__main__":
    print("conditional four-name ranks on five fields", four_name(), flush=True)
    print("full named tree activity counts and support sizes", literal_tree(), flush=True)
    tree_difference()
    print("nine-site support difference on fourteen prime powers and pin-event counts",
          no_failed_pin_controls(), flush=True)
    print("connected linear scope types and smaller gauge signings", linear_minimality(), flush=True)
    print("literal transfer tables and two-block support counts", chain_controls(), flush=True)
    print("direct prime/binary-extension forest comparisons and complete activities", forest_checks(), flush=True)
    print("mixed chain blocks, named sites, reduced support numerator bits", tall_chain(), flush=True)
