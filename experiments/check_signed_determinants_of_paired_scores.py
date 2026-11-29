"""Check physical matching weights, collapsed signs, finite-field rank, and determinant transcripts."""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from random import Random

from average_and_pointwise_projective_support import registered_prime
from check_random_scores_on_paired_permanent_prints import direct_path
from optimizing_affine_nae_with_parity_constrained_joins import perfect_matchings
from random_scores_on_paired_permanent_prints import doubled_host, fixed_panel_core, matrix_target
from signed_determinants_of_paired_scores import PairedMeasurement, lift_permutation, permutation_sign, restricted_signing
from signed_exact_cover_component_prints import mixed_print
from symmetric_rank_one_detectors import exact_det
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def reference_matching_sum(program, data, prime):
    """Unsigned sparse row enumeration, retiring columns as soon as they lose their last row."""
    scale, weights = data
    rows = [[] for _ in range(program.order)]
    for (i, j), value in zip(program.positions, weights, strict=True):
        rows[i].append((j, value))
    remaining = Counter(j for row in rows for j, _ in row)
    todo, seen = set(range(program.order)), set()
    partial = {0: scale}
    while todo:
        def boundary(i):
            return sum(int(j not in seen)-int(remaining[j] == 1) for j, _ in rows[i]), i
        i = min(todo, key=boundary)
        todo.remove(i)
        cols = [j for j, _ in rows[i]]
        remaining.subtract(cols)
        seen.update(cols)
        required = sum(1 << j for j in cols if not remaining[j])
        following = {}
        for mask, score in partial.items():
            for j, weight in rows[i]:
                choose = mask | (1 << j)
                if weight and choose != mask and required & ~choose == 0:
                    following[choose] = (following.get(choose, 0)+score*weight) % prime
        partial = following
    return partial.get((1 << program.order)-1, 0)


def literal_word(program, matching):
    bits = tuple(0 if e is None else (matching >> e) & 1 for e in program.sites)
    assert all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in program.core)
    return bits


def weight(bits, points, prime):
    result = 1
    for i, pair in zip(bits, points, strict=True):
        result = result*pair[i] % prime
    return result


def check_weights(rng):
    k33 = [(a, 3+b) for a, b in product(range(3), repeat=2)]
    graphs = [(6, k33), doubled_host(2)[:2]]
    totals = []
    for v, edges in graphs:
        p = 101
        program = PairedMeasurement(v, edges)
        matches = perfect_matchings(v, edges)
        words = [(mask, literal_word(program, mask)) for mask in matches]
        masks = [[(rng.randrange(1, p), rng.randrange(p)) for _ in program.sites] for _ in range(3)]
        for positions in ((0,), (0, 1), (2, 3), (0, 4, len(edges)-1)):
            points = [(1, 1)]*len(program.sites)
            for e in positions:
                points[program.reps[e]-1] = (0, 1)
            masks.append(points)
        points = [(1, 1)]*len(program.sites)
        head = [i for i, e in enumerate(program.sites) if e == 0]
        points[head[0]], points[head[1]] = (0, 1), (1, 0)
        masks.append(points)
        points = [(1, 1)]*len(program.sites)
        points[program.sites.index(None)] = (0, 1)
        masks.append(points)
        for points in masks:
            factors = program.factor(p, points)
            true = [(mask, weight(bits, points, p)) for mask, bits in words]
            assert reference_matching_sum(program, factors, p) == sum(w for _, w in true) % p
            for signing in (0, rng.getrandbits(len(edges))):
                want = sum(program.matching_sign(mask)*(-1)**((mask & signing).bit_count())*w
                           for mask, w in true) % p
                assert program.signed_value(p, factors, signing) == want
        totals.append((v, len(program.sites), len(matches), len(masks)))
    # A planar cubic cube admits a coherent signing over the integers, hence over every prime.
    edges = [(v, v ^ (1 << j)) for v in range(8) for j in range(3) if v < (v ^ (1 << j))]
    plane = PairedMeasurement(8, edges)
    matches = perfect_matchings(8, edges)
    signing = next(s for s in range(1 << len(edges)) if len({
        plane.matching_sign(m)*(-1)**((s & m).bit_count()) for m in matches}) == 1)
    sign = plane.matching_sign(matches[0])*(-1)**((signing & matches[0]).bit_count())
    for p in (7, 13, 101):
        raw = [(1, rng.randrange(p)) for _ in plane.sites]
        data = plane.factor(p, raw)
        assert reference_matching_sum(plane, data, p) == sign*plane.signed_value(p, data, signing) % p
    return totals, (len(matches), signing, sign)


def signs_on_fixed_hosts(rng):
    records = []
    for side in (3, 4, 6, 10):
        v, edges, base = doubled_host(side)
        prog = PairedMeasurement(v, edges)
        ident = lift_permutation(side, range(side))
        perms = [perm+tuple(range(3, side)) for perm in permutations(range(3))]
        masks = [lift_permutation(side, perm) | (ident << base) for perm in perms]
        parity_sum = 0
        for mask in masks:
            parity_sum ^= mask
            literal_word(prog, mask)
        assert parity_sum == 0 and prod(prog.matching_sign(mask) for mask in masks) == -1
        for _ in range(8):
            signing = rng.getrandbits(len(edges))
            common, small = restricted_signing(side, prog, signing)
            for perm, big in zip(perms, masks, strict=True):
                have = prog.matching_sign(big)*(-1)**((big & signing).bit_count())
                want = common*permutation_sign(perm)*prod(small[i][j] for i, j in enumerate(perm))
                assert have == want
        records.append((side, v, len(prog.sites), len(edges)))
    return records


def block_projection(rng):
    # The support-cover counts over the integers continue to hold modulo every registered prime.
    sizes = Counter()
    perm3 = list(permutations(range(3)))
    for values in product((-1, 1), repeat=9):
        a = [list(values[i:i+3]) for i in range(0, 9, 3)]
        perm = sum(prod(a[i][j] for i, j in enumerate(pi)) for pi in perm3)
        det = exact_det(a)
        assert abs(perm) in (2, 6) and abs(det) in (0, 4)
        sizes[bool(det)] += 1
    assert sizes[True] == 192 and sizes[False] == 320
    projected = []
    for side in (3, 6):
        v, edges, _ = doubled_host(side)
        prog = PairedMeasurement(v, edges)
        _, m, reps = fixed_panel_core(side)
        p = registered_prime(m)
        for _ in range(5):
            matrix = [[rng.choice((-1, 1)) if i//3 == j//3 else 0 for j in range(side)] for i in range(side)]
            sign = rng.getrandbits(len(edges))
            common, small = restricted_signing(side, prog, sign)
            points = matrix_target(matrix, m, reps)
            facts = prog.factor(p, points)
            value = prog.signed_value(p, facts, sign)
            expected = common*exact_det([[u*s for u, s in zip(row, sr, strict=True)]
                                         for row, sr in zip(matrix, small, strict=True)]) % p
            per = prod(sum(prod(matrix[q+i][q+j] for i, j in enumerate(pi)) for pi in perm3)
                       for q in range(0, side, 3)) % p
            assert value == expected and per and reference_matching_sum(prog, facts, p) == per
            projected.append((side, bool(value)))
    return sizes[True], sizes[False], projected


def adaptive_block_slice():
    p, depth, blocks = 11, 4, 3
    dets, perms = [], []
    for pattern in range(16):
        a, b, c, d = (1-2*((pattern >> j) & 1) for j in range(4))
        dets.append((a-1)*(d-1)-(b-1)*(c-1))
        perms.append(a*d+b*c+a+b+c+d)
    choices = list(product(range(16), repeat=blocks))
    exposures = []
    for h in range(16):
        def signing(step, previous):
            return tuple((7*h+(3+2*j)*step+(5+j)*previous+7*j*j) % 16 for j in range(blocks))
        hits = set()
        for step in range(depth):
            s = signing(step, 0)
            support = {x for x in choices if all(dets[u ^ v] for u, v in zip(s, x))}
            assert len(support) == 6**blocks
            hits.update(support)
        assert len(hits) <= depth*6**blocks
        for x in choices[::19]:
            labels = set()
            for scale in range(1, p):
                answer, ever_nonzero = 0, False
                for step in range(depth):
                    s = signing(step, answer)
                    answer = scale*prod(dets[u ^ v] for u, v in zip(s, x)) % p
                    ever_nonzero |= bool(answer)
                assert ever_nonzero == (x in hits)
                labels.add(scale*prod(perms[v] for v in x) % p)
            assert labels == set(range(1, p))
        exposures.append(len(hits))
    return len(choices), min(exposures), max(exposures), depth*6**blocks


def slopes(program, prime, points, aggregate):
    def evaluate(mods):
        raw = list(points)
        for e, v in mods.items():
            raw[program.reps[e]-1] = (1, v)
        data = program.factor(prime, raw)
        return (reference_matching_sum(program, data, prime),
                sum(c*program.signed_value(prime, data, s) for c, s in aggregate) % prime)

    for i in range(program.order):
        row = [e for e, (a, _) in enumerate(program.positions) if a == i]
        coefs = [evaluate({j: int(j == e) for j in row}) for e in row]
        for (e, (a, b)), (f, (c, d)) in combinations(zip(row, coefs), 2):
            delta = (a*d-b*c) % prime
            if delta:
                return (e, f), (a, c, b, d), evaluate({e: 0, f: 0}), evaluate
    raise ValueError("no nonzero minor on this numerical sample")


def joint_law(rng):
    records = []
    for k, p, exhaustive in ((2, 11, True), (3, None, False), (4, None, False)):
        v, edges, _ = doubled_host(k)
        g = PairedMeasurement(v, edges)
        if p is None:
            p = registered_prime(len(g.sites))
        raw = [(1, rng.randrange(1, p)) for _ in g.sites]
        signatures = [(1, rng.getrandbits(len(edges)))]
        if k == 4:
            signatures.append((3, rng.getrandbits(len(edges))))
        (e, f), (a, b, c, d), (z, u), evaluate = slopes(g, p, raw, signatures)
        values = list(product(range(p), repeat=2)) if exhaustive else [(rng.randrange(p), rng.randrange(p)) for _ in range(8)]
        images = set()
        for x, y in values:
            after = evaluate({e: x, f: y})
            assert after == ((z+a*x+b*y) % p, (u+c*x+d*y) % p)
            images.add(after)
        assert len(images) == len(set(values))
        records.append((k, p, e, f, (a*d-b*c) % p, len(images)))
    # Two determinants with independently readable values can resolve both concealed row entries.
    p = 13
    table = {}
    for x, y in product(range(p), repeat=2):
        matrix = [[x, y, 1], [1, 1, 1], [1, 2, 3]]
        d1 = exact_det(matrix) % p
        matrix[0][0] = -x
        d2 = exact_det(matrix) % p
        assert ((d1-d2)*pow(2, -1, p) % p, (2-d1-d2)*pow(4, -1, p) % p) == (x, y)
        table[d1, d2] = (5*x+4*y+3) % p
    assert len(table) == p**2
    return records, len(table)


def complete_print(rng):
    # The smaller earlier paired K3,3 encoding permits the entire registered exterior to be materialized.
    edges = [(a, 3+b) for a, b in product(range(3), repeat=2)]
    ports = [[i+1 for i, ends in enumerate(edges) if vertex in ends] for vertex in range(6)]
    core, fields = mixed_print(ports)
    slots = tuple(v-1 if v else None for v in fields)
    layout = core, slots, tuple(fields.index(i+1)+1 for i in range(9))
    graph = PairedMeasurement(6, edges, layout)
    words = [literal_word(graph, mask) for mask in perfect_matchings(6, edges)]
    m = len(slots)
    n, p = (m+16)**3, registered_prime(m)
    rows = ternary_padded_formula(core, m, n, 1)
    assert len(rows) > n and max(Counter(abs(v) for row in rows for v in row).values()) == 8
    s = rng.getrandbits(9)
    predictor = graph.hash_predictor(0, s)
    matches, live, equal = 0, 0, 0
    for _ in range(16):
        points = [(1, x) if x < p else (0, 1) for x in (rng.randrange(p+1) for _ in range(n))]
        h = rng.randrange(1 << (p-1).bit_length())
        outer = direct_path(p, points[m:])
        true = outer*sum(weight(bits, points[:m], p) for bits in words) % p
        signed = outer*graph.signed_value(p, graph.factor(p, points[:m]), s) % p
        bit = predictor(p, rows, points, h)
        assert bit == (h & signed).bit_count() % 2
        matches += bit == (h & true).bit_count() % 2
        live += bool(outer)
        equal += bool(outer) and true == signed
    return n, p, matches, live, equal


if __name__ == "__main__":
    rng = Random(771309)
    print("Physical weights, axes and coherent cube orientation", check_weights(rng), flush=True)
    print("Six lifted words, sign product and odd pin circuit on each host", signs_on_fixed_hosts(rng), flush=True)
    print("Sign blocks and actual projected determinant checks", block_projection(rng), flush=True)
    print("Adaptive zero transcript on hidden sign blocks, exposed assignments and bound",
          adaptive_block_slice(), flush=True)
    print("Joint affine pairs, nonzero minors and two-determinant table", joint_law(rng), flush=True)
    print("Full K3,3 print, field, matching hash replies, live masks and exact scalar hits", complete_print(rng), flush=True)
