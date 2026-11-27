"""Exact finite controls for equitable native flag responses and noisy readout."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from hamming_ball_masks import hash_masks


def equitable_colorings(graph):
    """Rational elimination on A+d/2 I with no vertex-class information."""
    n = len(graph)
    degree = len(graph[0])
    assert degree > 0 and degree % 2 == 0 and all(len(row) == degree for row in graph)
    matrix = [[Q(int(j in graph[i]) + (degree // 2 if i == j else 0)) for j in range(n)] for i in range(n)]
    pivots = []
    for col in range(n):
        pos = len(pivots)
        index = next((i for i in range(pos, n) if matrix[i][col]), None)
        if index is None:
            continue
        matrix[pos], matrix[index] = matrix[index], matrix[pos]
        pivot = matrix[pos][col]
        matrix[pos] = [x/pivot for x in matrix[pos]]
        for i in range(n):
            if i != pos and matrix[i][col]:
                multiple = matrix[i][col]
                matrix[i] = [a - multiple*b for a, b in zip(matrix[i], matrix[pos])]
        pivots.append(col)
    free = [j for j in range(n) if j not in pivots]
    solutions = []
    for choices in product(range(3), repeat=len(free)):
        indicators = []
        for color in range(3):
            y = [Q(0)] * n
            for j, choice in zip(free, choices):
                y[j] = 2 if choice == color else -1
            for row, pivot in zip(matrix, pivots):
                y[pivot] = -sum(row[j]*y[j] for j in free)
            indicators.append(y)
        columns = list(zip(*indicators))
        if not all(sorted(column) == [-1, -1, 2] for column in columns):
            continue
        colors = tuple(c.index(2) for c in columns)
        if all(colors[i] != colors[j] for i, row in enumerate(graph) for j in row):
            assert all(sum(colors[v] == c for v in row) == (0 if colors[i] == c else degree // 2)
                       for i, row in enumerate(graph) for c in range(3))
            solutions.append(colors)
    return solutions, len(free)


def small_cover():
    p = 5
    es = [(a, b) for a, b in combinations(range(6), 2) if a//2 != b//2]
    voltages = [4, 1, 0, 2, 2, 3, 0, 3, 2, 2, 3, 4]
    relabel = list(range(6*p))
    Random(622).shuffle(relabel)
    graph = [set() for _ in relabel]
    for (a, b), voltage in zip(es, voltages):
        for i in range(p):
            u, v = relabel[a*p+i], relabel[b*p+(i+voltage) % p]
            graph[u].add(v)
            graph[v].add(u)
    return graph


def girth(graph):
    best = len(graph)+1
    for root in range(len(graph)):
        pending, depth, parent = deque([root]), {root: 0}, {root: -1}
        while pending:
            i = pending.popleft()
            for j in graph[i]:
                if j not in depth:
                    depth[j] = depth[i]+1
                    parent[j] = i
                    pending.append(j)
                elif parent[i] != j:
                    best = min(best, depth[i]+depth[j]+1)
    return best


def compile_proper(graph, colors):
    # One 2-bit nonzero vertex code, two native XOR outputs per edge, and
    # three private pins per binary nonzero test.
    bits = [((color+1) >> j) & 1 for color in colors for j in range(2)]
    clauses = []
    pairs = [(2*i, 2*i+1) for i in range(len(graph))]
    for i, adj in enumerate(graph):
        for j in sorted(adj):
            if j <= i:
                continue
            pair = []
            for b in range(2):
                first, second, out = 2*i+b, 2*j+b, len(bits)
                bits.append(bits[first] ^ bits[second])
                pair.append(out)
                for x, y in product(range(2), repeat=2):
                    clauses.append(((first, second, out), x | (y << 1) | ((1 ^ x ^ y) << 2)))
            pairs.append(tuple(pair))
    for u, v in pairs:
        zero = len(bits)
        bits.extend((0, 0, 0))
        clauses.extend(((zero, zero+1, zero+2), corner) for corner in range(1, 8))
        clauses.append(((u, v, zero), 0))
    return clauses, sum(a << j for j, a in enumerate(bits)), len(bits)


def local(word, sites):
    return sum(((word >> site) & 1) << i for i, site in enumerate(sites))


def graph_checks():
    graph = small_cover()
    assert girth(graph) == 5
    colorings, dimension = equitable_colorings(graph)
    assert dimension == 2 and len(colorings) == 6
    clauses, word, bits = compile_proper(graph, colorings[0])
    assert all(local(word, scope) != b for scope, b in clauses)
    rng = Random(78921)
    comparisons = 0
    for _ in range(16):
        u = rng.getrandbits(bits)
        for scope, corner in clauses:
            assert (local(u, scope) == (corner ^ local(word, scope))) == (local(u ^ word, scope) == corner)
        comparisons += len(clauses)
    # A proper bipartite graph can have no 3-coloring with equal neighbor
    # counts. Rejection of this structural option is not a SAT decision.
    bipartite = [set(range(4, 8)) if i < 4 else set(range(4)) for i in range(8)]
    assert equitable_colorings(bipartite) == ([], 0)
    return len(graph), len(clauses), comparisons


def soft_checks():
    k, z = 4, 0b1101
    masks = hash_masks(k, 4, 0b111, 1)
    union_counts = Counter(a | b for a, b in product(masks, repeat=2))
    scale = sum(union_counts.values())
    weights = [sum(n for s, n in union_counts.items() if not s & error) for error in range(1 << k)]
    for error in range(16):
        miss = sum(not (mask & error) for mask in masks)
        assert weights[error] == miss**2
    # To enumerate every correlated anchor and every requery, this finite
    # control uses binary equality symbols and a complete-refresh 2-step walk.
    samples = []
    for u, seed in product(range(16), range(4)):
        truth = 15 ^ u ^ z
        if seed == 0:
            e = 0
        elif seed == 1:
            e = 1 << ((u ^ (u >> 2)) & 3)
        elif seed == 2:
            e = 0b0011 if (u & 4) else 0
        else:
            e = 15
        samples.append((u, truth ^ e, e))
    alpha = Q(sum(e.bit_count() <= 1 for _, _, e in samples), len(samples))
    qualifying = comparisons = 0
    recovered = 0
    for held in (0b0101, 0b1010):
        best_score = None
        best_decoded = None
        pairs_good = 0
        for anchor_u, anchor_y, anchor_e in samples:
            queries = [s for s in samples if not (s[0] ^ anchor_u) & held]
            weighted_total = weighted_errors = direct_score = 0
            candidate_errors = [[0, 0] for _ in range(k)]
            for u, y, e in queries:
                pairs_good += (anchor_e.bit_count() <= 1 and e.bit_count() <= 1)
                w = weights[(anchor_y ^ y) & held]
                weighted_total += w
                weighted_errors += e.bit_count() * w
                direct_score += weights[anchor_e] * (2 - e.bit_count()) * w
                for i in range(k):
                    for symbol in (0, 1):
                        predicted = (u >> i) & 1 == symbol
                        candidate_errors[i][symbol] += w * (predicted != ((y >> i) & 1))
            assert direct_score == weights[anchor_e] * (2*weighted_total - weighted_errors)
            assert weighted_errors == sum(candidate_errors[i][(z >> i) & 1] for i in range(k))
            score = Q(direct_score, len(queries)*scale**2)
            if score > 0:
                assert weighted_total > 0 and weighted_errors < 2 * weighted_total
                qualifying += 1
            decoded = sum((int(errs[1] < errs[0])) << i for i, errs in enumerate(candidate_errors))
            if best_score is None or score > best_score:
                best_score = score
                best_decoded = decoded
            comparisons += 1
        assert Q(pairs_good, len(samples) * len(queries)) >= alpha**2
        assert best_score > 0 and not ((best_decoded ^ z) & (15 ^ held))
        recovered |= best_decoded & (15 ^ held)
    assert recovered == z
    return comparisons, qualifying, alpha


def ternary_soft_readout():
    # Two actual disjoint ternary query symbols; both error flags may depend
    # on the shared seed and on the other triple's input bits.
    corners = (5, 2)
    samples = []
    for u, seed in product(range(64), range(4)):
        digits = (u & 7, u >> 3)
        truth = sum(int(value == z) << i for i, (value, z) in enumerate(zip(digits, corners)))
        if seed < 2:
            error = 0
        elif seed == 2:
            error = 1 << ((u & 0b101101).bit_count() % 2)
        else:
            error = 3
        samples.append((digits, truth ^ error, error))
    weight = (16, 9)  # twice-unioned fair 1/4 selectors on one held site
    accepted = []
    compare = 0
    for held in (0, 1):
        free = 1 - held
        found = []
        for x, anchor_flags, _ in samples:
            mismatches = [0] * 8
            denominator = 0
            for digits, flags, _ in samples:
                if digits[held] != x[held]:
                    continue
                w = weight[((anchor_flags ^ flags) >> held) & 1]
                denominator += w
                y = (flags >> free) & 1
                for z in range(8):
                    mismatches[z] += w * ((digits[free] == z) != y)
            assert denominator > 0
            found.append(min(range(8), key=mismatches.__getitem__))
            compare += 8
        assert corners[free] in found
        accepted.append(found.count(corners[free]))
    return compare, tuple(accepted)


def main():
    vertices, native_clauses, translated = graph_checks()
    comparisons, qualifying, alpha = soft_checks()
    rates, correct = ternary_soft_readout()
    print(f"Relabeled {vertices}-vertex girth-five cover: dimension two, six equitable colorings; "
          f"{native_clauses} original clauses, {translated} translated-flag comparisons")
    print(f"{comparisons} exact soft anchor scores, {qualifying} positive, error-one coverage {alpha}; "
          "both complementary readouts recovered the same fixed word")
    print(f"{rates} exact ternary-symbol mismatch numerators, anchors recovering each true corner {correct}")


if __name__ == "__main__":
    main()
