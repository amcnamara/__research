"""Literal controls for cold equality phases and the influence of pinned heat-bath sites."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from check_affine_xor_path_evidence import direct_loss
from planar_cold_clause_partition import COLD


BITS = (0, 1)


def equality_packet(u, v, helper):
    return ((u, -v, helper), (u, -v, -helper), (-u, v, helper), (-u, v, -helper))


def cold_graph_checks():
    graphs = {
        "tetrahedron": (4, list(combinations(range(4), 2))),
        "bipartite": (6, [(i, j) for i in range(3) for j in range(3, 6)]),
        "cube": (8, [(i, i ^ (1 << k)) for i in range(8) for k in range(3) if not i >> k & 1]),
    }
    native = local = cuts = variances = pivots = 0
    for n, edges in graphs.values():
        packets = [equality_packet(u+1, v+1, n+j+1) for j, (u, v) in enumerate(edges)]
        for (u, v), packet in zip(edges, packets):
            h = abs(packet[0][2])
            for a, b, z in product(BITS, repeat=3):
                assert direct_loss(packet, {u+1: a, v+1: b, h: z}) == (a ^ b)
                local += 1
        rows = sum(packets, ())
        if n == 4:
            for bits in product(BITS, repeat=n+len(edges)):
                assert direct_loss(rows, dict(enumerate(bits, 1))) == sum(bits[u] ^ bits[v] for u, v in edges)
                native += 1

        masses = {}
        for x in product(BITS, repeat=n):
            cut = sum(x[u] ^ x[v] for u, v in edges)
            assert cut >= min(sum(x), n-sum(x)) and (cut >= 3 or len(set(x)) == 1)
            assert cut == direct_loss(rows, dict(enumerate((*x, *([0]*len(edges))), 1)))
            masses[x] = COLD ** cut
            cuts += 1
        z = sum(masses.values())
        variance = sum(w*(2*sum(x)-n)**2 for x, w in masses.items()) / (4*z)
        majority_variance = sum(w for x, w in masses.items() if 2*sum(x) != n) / z
        # Global flip makes the centered Hamming weight and the signed majority mean zero.
        assert sum(w*(2*sum(x)-n) for x, w in masses.items()) == 0
        assert sum(w*((2*sum(x) > n) - (2*sum(x) < n)) for x, w in masses.items()) == 0
        phase_probability = 2/z
        assert phase_probability >= 1/(1 + ((1 << (n-1))-1)*COLD**3)
        assert 1 >= majority_variance >= 4*variance/n**2 >= phase_probability
        # Independent pair-event sum reconstructs the variance from all pinned differences.
        pair_sum = F(0)
        for i, j in product(range(n), repeat=2):
            both = sum(w for x, w in masses.items() if x[j] and x[i])
            p1_minus_p0 = 4*both/z - 1
            pair_sum += p1_minus_p0/4
            assert p1_minus_p0 >= 2*phase_probability-1
        assert pair_sum == variance
        variances += 1

        for i in range(n):
            neighbors = [v if u == i else u for u, v in edges if i in (u, v)]
            assert len(neighbors) == 3
            probabilities = []
            for bits in product(BITS, repeat=3):
                x = [0]*n
                for j, b in zip(neighbors, bits):
                    x[j] = b
                zero = masses[tuple(x)]
                x[i] = 1
                probabilities.append(masses[tuple(x)] / (zero+masses[tuple(x)]))
            # All quantile maps between the extremes are nonconstant symmetric maps on 3 bits.
            assert 3*(max(probabilities)-min(probabilities)) == 3*(1-COLD**3)/(1+COLD**3)
            for j in range(3):
                gap = max(abs(p - probabilities[k ^ (1 << j)]) for k, p in enumerate(probabilities))
                assert gap == (1-COLD)/(1+COLD) and 3*gap > 1
                pivots += 1
    return dict(full_words=native, local_assignments=local, cuts=cuts, variances=variances, pivotal_neighbors=pivots)


def neutral_join_checks():
    # A fresh XOR output connects the printed formula while leaving the two endpoint laws independent.
    rows = tuple(tuple(-site if b else site for site, b in zip((1, 5, 9), (u, v, 1 ^ u ^ v)))
                 for u, v in product(BITS, repeat=2))
    for u, v, z in product(BITS, repeat=3):
        assert direct_loss(rows, {1: u, 5: v, 9: z}) == (z ^ u ^ v)
    free_helpers = 1 << 12  # six equality helpers per tetrahedron
    atoms = {x: COLD**sum(x[u] ^ x[v] for u, v in combinations(range(4), 2))
             for x in product(BITS, repeat=4)}
    z = sum(atoms.values())
    for x, y in product(atoms, repeat=2):
        actual = free_helpers*atoms[x]*atoms[y]*sum(
            COLD ** direct_loss(rows, {1: x[0], 5: y[0], 9: h}) for h in BITS
        )
        assert actual / (free_helpers*(1+COLD)*z*z) == (atoms[x]/z)*(atoms[y]/z)
    return dict(xor_assignments=8, joined_visible_words=len(atoms)**2)


def solve(matrix, rhs):
    """Exact elimination for the path sums of walks stopped at a pinned vertex."""
    rows = [list(row)+[value] for row, value in zip(matrix, rhs)]
    for i in range(len(rows)):
        pivot = next(k for k in range(i, len(rows)) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k in range(len(rows)):
            if i != k:
                coeff = rows[k][i]
                rows[k] = [v - coeff*b for v, b in zip(rows[k], rows[i])]
    return [row[-1] for row in rows]


def literal_maps(i, parents, probability):
    """Intersect a single shared uniform threshold with all literal conditional probabilities."""
    values = {x: probability(i, dict(zip(parents, x))) for x in product(BITS, repeat=len(parents))}
    ends = sorted({F(0), F(1), *values.values()})
    maps = []
    for lo, hi in zip(ends, ends[1:]):
        outputs = {x: (lo+hi)/2 < p for x, p in values.items()}
        reads = tuple(j for k, j in enumerate(parents)
                      if any(outputs[x] != outputs[(*x[:k], 1-x[k], *x[k+1:])] for x in outputs))
        truth = {tuple(x[parents.index(j)] for j in reads): y for x, y in outputs.items()}
        maps.append((hi-lo, reads, truth))
    return maps


def signed_pinning_checks():
    # Same four-cycle, signs, fields and edge weights as the cyclic counting control.
    signs = (1, 0, 1, 1)
    fields = (F(5, 4), F(6, 5), F(7, 8), F(8, 9))
    n = len(fields)
    atoms = {x: prod(fields[i]**x[i] * F(11, 10)**((x[i] ^ x[(i+1) % n]) == signs[i])
                    for i in range(n)) for x in product(BITS, repeat=n)}

    def one(site, pins):
        weights = [sum(w for x, w in atoms.items() if x[site] == b and all(x[j] == h for j, h in pins.items()))
                   for b in BITS]
        return weights[1]/sum(weights)

    boundaries = comparisons = covariances = strict = 0
    for flags in product((None, 0, 1), repeat=n):
        pins = {i: b for i, b in enumerate(flags) if b is not None}
        free = sorted(set(range(n)) - set(pins))
        if len(free) < 2:
            continue
        a = [[F(0)]*n for _ in range(n)]
        for i in free:
            near = tuple(j for j in ((i-1) % n, (i+1) % n) if j not in pins)
            for mass, reads, _ in literal_maps(i, near, lambda site, val: one(site, pins | val)):
                for j in reads:
                    a[i][j] += mass
            assert sum(a[i]) < F(1, 4)
        for size in range(1, len(free)):
            for boundary in combinations(free, size):
                interior = [i for i in free if i not in boundary]
                h = solve([[F(i == j)-a[i][j] for j in interior] for i in interior],
                          [sum(a[i][j] for j in boundary) for i in interior])
                assert all(0 <= x < 1 for x in h)
                boundaries += 1
                for i, bound in zip(interior, h):
                    marginals = [one(i, pins | dict(zip(boundary, x))) for x in product(BITS, repeat=size)]
                    for u, v in combinations(marginals, 2):
                        assert abs(u-v) <= bound
                        comparisons += 1
                        strict += 0 < abs(u-v) < bound
                    if size == 1:
                        j = boundary[0]
                        pj = one(j, pins)
                        both = sum(w for x, w in atoms.items() if x[i] and x[j]
                                   and all(x[k] == b for k, b in pins.items()))
                        total = sum(w for x, w in atoms.items() if all(x[k] == b for k, b in pins.items()))
                        cov = both/total - one(i, pins)*pj
                        assert cov == pj*(1-pj)*(marginals[1]-marginals[0])
                        assert abs(cov) <= bound/4
                        covariances += 1
    assert strict > 0
    return dict(stopped_systems=boundaries, pin_comparisons=comparisons, covariances=covariances,
                strict_nonzero=strict)


def disjoint_history_checks():
    # A two-read cap has a genuine one-parent completion and an unresolved branch
    # on this signed cycle with alternating edge strengths.
    n = 12
    roots = (0, 6)
    odds = (F(5, 4), F(10, 9))*6

    def conditional(i, values):
        left, right = (i-1) % n, (i+1) % n
        weights = [odds[left]**((values[left] ^ b) == (left % 3 == 0)) *
                   odds[i]**((values[right] ^ b) == (i % 3 == 0)) for b in BITS]
        return weights[1]/sum(weights)

    maps = [literal_maps(i, ((i-1) % n, (i+1) % n), conditional) for i in range(n)]

    def prior(t, j):
        return t-1-(t-1-j) % n

    def tape_sites(root):
        return {root} | {max(prior(root, j) for j in reads) for _, reads, _ in maps[root] if reads}

    def read(root, tape):
        _, reads, truth = tape[root]
        if not reads:
            return int(truth[()])
        if len(reads) > 1:
            return None
        _, children, parent_truth = tape[prior(root, reads[0])]
        return None if children else int(truth[(int(parent_truth[()]),)])

    def law(observed):
        nodes = sorted(set().union(*(tape_sites(root) for root in observed)))
        answer = Counter()
        count = 0
        for actions in product(*(maps[t % n] for t in nodes)):
            tape = dict(zip(nodes, actions))
            answer[tuple(read(root, tape) for root in observed)] += prod(a[0] for a in actions)
            count += 1
        assert sum(answer.values()) == 1
        return answer, count

    assert tape_sites(roots[0]).isdisjoint(tape_sites(roots[1]))
    joint, count = law(roots)
    first, second = [law((i,))[0] for i in roots]
    assert len(joint) == 9
    for (a, b), mass in joint.items():
        assert mass == first[a,] * second[b,]
    return dict(shared_tapes=count, joint_outcomes=len(joint))


def tilted_chart_checks():
    n = 4
    signs = (1, 0, 1, 1)
    fields = (F(5, 4), F(6, 5), F(7, 8), F(8, 9))
    atoms = {x: prod(fields[i]**x[i] * F(11, 10)**((x[i] ^ x[(i+1) % n]) == signs[i])
                    for i in range(n)) for x in product(BITS, repeat=n)}

    def influences(law):
        def one(i, values):
            zero = [0]*n
            for j, b in values.items():
                zero[j] = b
            other = zero.copy()
            other[i] = 1
            return law[tuple(other)] / (law[tuple(zero)] + law[tuple(other)])

        a = [[F(0)]*n for _ in range(n)]
        c = [[F(0)]*n for _ in range(n)]
        for i in range(n):
            near = ((i-1) % n, (i+1) % n)
            for mass, support, _ in literal_maps(i, near, one):
                for j in support:
                    a[i][j] += mass
            for k, j in enumerate(near):
                c[i][j] = max(abs(one(i, dict(zip(near, x))) -
                                  one(i, dict(zip(near, (*x[:k], 1-x[k], *x[k+1:])))))
                              for x in product(BITS, repeat=2))
                assert c[i][j] <= a[i][j]
        return a, c

    read, tv = influences(atoms)
    rho = max(map(sum, tv))
    counts = moments = geometric = pinned = susceptibility = 0
    for direction in product((-1, 0, 1), repeat=n):
        visible = sum(b != 0 for b in direction)
        if not visible:
            continue
        score = {x: sum(s*b for s, b in zip(direction, x)) for x in atoms}
        for multiplier in (F(1, 2), F(2, 3), F(3, 2), F(2)):
            tilted = {x: w * multiplier**score[x] for x, w in atoms.items()}
            z = sum(tilted.values())
            mean = sum(w*score[x] for x, w in tilted.items())/z
            var = sum(w*(score[x]-mean)**2 for x, w in tilted.items())/z
            a, c = influences(tilted)
            factor = max(multiplier, 1/multiplier)
            assert max(map(sum, c)) <= factor*rho < 1
            assert var <= visible / (4*(1-factor*rho))
            moments += 1
            means = [sum(w for x, w in tilted.items() if x[i])/z for i in range(n)]
            abs_cov = [[F(0)]*n for _ in range(n)]
            for j in range(n):
                other = [i for i in range(n) if i != j]
                hits = solve([[F(i == k)-c[i][k] for k in other] for i in other],
                             [c[i][j] for i in other])
                for i, hit in zip([*other, j], [*hits, F(1)]):
                    p11 = sum(w for x, w in tilted.items() if x[i] and x[j])/z
                    cov = p11 - means[i]*means[j]
                    difference = p11/means[j] - (means[i]-p11)/(1-means[j])
                    assert cov == difference*means[j]*(1-means[j]) and abs(difference) <= hit
                    abs_cov[i][j] = abs(cov)
                    pinned += 1
            green = solve([[F(i == j)-c[i][j] for j in range(n)] for i in range(n)],
                          [F(s != 0) for s in direction])
            for i in range(n):
                assert sum(abs_cov[i][j] for j in range(n) if direction[j]) <= green[i]/4
                susceptibility += 1
            for i in range(n):
                odds = multiplier ** direction[i]
                repeats = max(odds, 1/odds)
                for j in range(n):
                    assert a[i][j] <= repeats*read[i][j]
                    assert c[i][j] <= repeats*tv[i][j]
                    counts += 1
                for x in atoms:
                    if x[i]:
                        continue
                    y = (*x[:i], 1, *x[i+1:])
                    p = atoms[y] / (atoms[x]+atoms[y])
                    q = tilted[y] / (tilted[x]+tilted[y])
                    # The new coin is a geometric OR or AND. Its success solves the
                    # one-step recursion after the first old trial and stopping test.
                    if odds >= 1:
                        assert q == p + (1-p)*(1-1/odds)*q
                    else:
                        assert q == p*(odds+(1-odds)*q)
                    geometric += 1
    return dict(tilted_read_entries=counts, signed_variances=moments, geometric_coins=geometric,
                tilted_pin_differences=pinned, visible_susceptibilities=susceptibility)


def nonthreshold_coins():
    # Incomparable truth sets exclude a common-quantile representation of this map distribution.
    words = list(product(BITS, repeat=3))
    maps = [tuple(int(f(*x)) for x in words) for f in (
        lambda a, b, c: a ^ b, lambda a, b, c: 1-a, lambda a, b, c: b and not c,
        lambda a, b, c: 0, lambda a, b, c: 1)]
    masses = tuple(F(k, 18) for k in (1, 2, 3, 5, 7))
    assert any(a > b for a, b in zip(*maps[:2])) and any(a < b for a, b in zip(*maps[:2]))

    def support(truth):
        return {j for j in range(3) if any(b != truth[i ^ (1 << (2-j))] for i, b in enumerate(truth))}

    support_sets = list(map(support, maps))
    exact_reads = [sum(p for s, p in zip(support_sets, masses) if j in s) for j in range(3)]
    coins = read_bounds = subsets = 0
    for odds in (F(1, 3), F(2, 3), F(1), F(3, 2), F(3)):
        stop = min(odds, 1/odds)
        # Invert P(all K sampled labels belong to S) for a geometric K>=1.
        seen = {}
        final = Counter()
        touched = [F(0)]*3
        for mask in range(1 << len(maps)):
            labels = [k for k in range(len(maps)) if mask >> k & 1]
            p = sum((masses[k] for k in labels), F(0))
            seen[mask] = stop*p/(1-(1-stop)*p) - sum(v for h, v in seen.items() if h & mask == h)
            assert seen[mask] >= 0
            subsets += 1
            if not labels:
                assert seen[mask] == 0
                continue
            for j in set().union(*(support_sets[k] for k in labels)):
                touched[j] += seen[mask]
            combine = max if odds >= 1 else min
            truth = tuple(combine(maps[k][i] for k in labels) for i in range(len(words)))
            final[truth] += seen[mask]
        assert sum(final.values()) == 1
        for j, p in enumerate(exact_reads):
            effective = sum(w for truth, w in final.items() if j in support(truth))
            assert effective <= touched[j] == p/(stop+(1-stop)*p) <= p/stop
            read_bounds += 1
        for i in range(len(words)):
            p = sum(w*truth[i] for truth, w in zip(maps, masses))
            q = sum(w*truth[i] for truth, w in final.items())
            assert q == odds*p/(1+(odds-1)*p)
            coins += 1
    return dict(label_subsets=subsets, arbitrary_map_coins=coins, support_bounds=read_bounds)


if __name__ == "__main__":
    print("Cold proper equality graphs", cold_graph_checks())
    print("Proper constant-transfer joins", neutral_join_checks())
    print("Pinned signed-cycle influences", signed_pinning_checks())
    print("Separated truncated threshold histories", disjoint_history_checks())
    print("Signed Gibbs tilts and geometric update representations", tilted_chart_checks())
    print("Geometric OR/AND of nonthreshold maps", nonthreshold_coins())
