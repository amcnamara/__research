"""Compare exact couplings, isomorphisms and reachable numbered physical queries."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from affine_orbit_tests_for_native_pair_merges import apply_columns, echelon
from check_coded_inputs_for_the_physical_gap import proper_loss
from intersecting_physical_queries_on_sat_restrictions import decide_from_edges, pair_relation, printed_restriction, verified_word
from matching_tapes_for_printed_energy_queries import (
    affine_coupling, clause_payload, clause_residuals, emit_tag, graph_tag, guarded_tag, mode_ranks,
    pack_cycle, read_clauses, read_restriction, recover_graph_map, recover_tensor_change,
    tensor_tag, transport_tensor_frames,
)


def histogram_agreement(left, right):
    n, m = left.total(), right.total()
    return sum(min(Fraction(v, n), Fraction(right[k], m)) for k, v in left.items())


def affine_tests():
    rng = Random(85463)
    trials = joint = conditioned = 0
    for n, m in product(range(6), repeat=2):
        for _ in range(21):
            width = rng.randrange(1, 7)
            a, b = rng.getrandbits(width), rng.getrandbits(width)
            left = tuple(rng.getrandbits(width) for _ in range(n))
            right = tuple(rng.getrandbits(width) for _ in range(m))
            lval = [a ^ apply_columns(left, i) for i in range(1 << n)]
            rval = [b ^ apply_columns(right, i) for i in range(1 << m)]
            c = affine_coupling(left, a, right, b)
            assert c.agreement == histogram_agreement(Counter(lval), Counter(rval))
            pairs = [c.tapes(t) for t in range(1 << c.fair_bits)]
            assert set(Counter(p[0] for p in pairs).values()) == {1 << (c.fair_bits - n)}
            assert set(Counter(p[1] for p in pairs).values()) == {1 << (c.fair_bits - m)}
            good = [p for p in pairs if lval[p[0]] == rval[p[1]]]
            assert Fraction(len(good), len(pairs)) == c.agreement
            if good:
                direct = Counter(c.tapes(t, matched=True) for t in range(len(pairs)))
                assert direct == Counter({p: k * (1 << c.mismatch_bits) for p, k in Counter(good).items()})
                conditioned += len(direct)
            else:
                try:
                    c.tapes(0, matched=True)
                except ValueError:
                    pass
                else:
                    raise AssertionError("a disjoint image supplied a match")
            joint += len(pairs)
            trials += 1
    left = tuple(1 << j for j in range(128)) + (0,) * 9
    right = tuple(1 << j for j in range(96, 224)) + (0,) * 17
    c = affine_coupling(left, 3 << 100, right, 9 << 99)
    assert c.agreement == Fraction(1, 1 << 96)
    for _ in range(256):
        x, y = c.tapes(rng.getrandbits(c.fair_bits), matched=True)
        assert (apply_columns(left, x) ^ (3 << 100)) == (apply_columns(right, y) ^ (9 << 99))
    return trials, joint, conditioned, c.agreement


def quadratic_tests():
    inventory = [tuple(i * s for i, s in enumerate(signs, 1)) for signs in product((-1, 1), repeat=3)]
    tapes = zeroes = 0
    for mask in range(256):
        clauses = tuple(row for i, row in enumerate(inventory) if mask & (1 << i))
        verified = Counter()
        for t in range(1 << (3 + len(clauses))):
            if clause_residuals(clauses, 3, t) == 0:
                assert proper_loss(clauses, t & 7) == 0
                verified[t & 7] += 1
            tapes += 1
        assert verified == {x: 1 for x in range(8) if proper_loss(clauses, x) == 0}
        zeroes += verified.total()
    return tapes, zeroes


def rename(g, perm):
    edges = list(combinations(range(len(perm)), 2))
    index = {e: j for j, e in enumerate(edges)}
    return sum(((g >> j) & 1) << index[tuple(sorted((perm[a], perm[b])))]
               for j, (a, b) in enumerate(edges))


def graph_tests():
    perms = list(permutations(range(4)))
    laws = [Counter([1 + rename(g, p) for p in perms] + [0] * 8) for g in range(64)]
    iso = different = 0
    for g, a in enumerate(laws):
        orbit = {rename(g, p) for p in perms}
        for h, b in enumerate(laws):
            assert sum((a & b).values()) == (32 if h in orbit else 8)
            assert (a == b) == (h in orbit)
            if h in orbit:
                iso += 1
            else:
                different += 1

    laws = [Counter() for _ in range(8)]
    guarded = [[Counter() for _ in range(8)] for _ in range(2)]
    n, width = 3, 4
    transports = full = 0
    for frame in product(range(1 << width), repeat=n):
        full += len(echelon(frame)) == n
        for g, hist in enumerate(laws):
            tag = graph_tag(g, frame, width)
            hist[tag] += 1
            for side in (0, 1):
                guarded[side][g][guarded_tag(tag, (frame,), side)] += 1
        if len(echelon(frame)) == n and frame[0] == 7:
            for p in permutations(range(n)):
                nxt = tuple(frame[p.index(j)] for j in range(n))
                for g in (1, 3, 6):
                    assert recover_graph_map(g, rename(g, p), frame, nxt, width) == p
                    transports += 1
    worst = Fraction(0)
    for g, a in enumerate(laws):
        for h, b in enumerate(laws):
            overlap = Fraction(sum((a & b).values()), a.total())
            regular = sum((guarded[0][g] & guarded[1][h]).values())
            if g.bit_count() == h.bit_count():
                assert a == b and regular == full
            else:
                assert regular == 0 and overlap <= 1 - Fraction(full, a.total())
                worst = max(worst, overlap)
    assert worst == Fraction(289, 1024)
    return iso, different, sum(h.total() for h in laws), transports, worst


def tensor_tests():
    shape = (2, 2, 2)
    matrices = list(product(range(4), repeat=2))
    group = [m for m in matrices if len(echelon(m)) == 2]
    reps = []
    covered = set()
    changes = 0
    for t in range(256):
        if t in covered or mode_ranks(t, shape) != shape:
            continue
        reps.append(t)
        for change in product(group, repeat=3):
            transformed = tensor_tag(t, change, shape)
            covered.add(transformed)
            result = recover_tensor_change(transformed, t, ((1, 2),) * 3, change, shape)
            assert result == change
            changes += 1
    laws = [Counter(tensor_tag(t, f, shape) for f in product(matrices, repeat=3)) for t in reps]
    for a, b in combinations(laws, 2):
        assert sum((a & b).values()) <= 16**3 - 6**3
    guarded = []
    for t in reps:
        sides = [Counter(), Counter()]
        for f in product(matrices, repeat=3):
            for side in (0, 1):
                sides[side][guarded_tag(tensor_tag(t, f, shape), f, side)] += 1
        guarded.append(sides)
    for i, a in enumerate(guarded):
        for j, b in enumerate(guarded):
            assert sum((a[0] & b[1]).values()) == (6**3 if i == j else 0)
    rng = Random(954913)
    big = (5, 4, 3)
    widths = tuple(n + 6 for n in big)
    good = 0
    for _ in range(256):
        t = rng.getrandbits(60)
        if mode_ranks(t, big) != big:
            continue
        first = tuple(tuple(rng.getrandbits(w) for _ in range(n)) for n, w in zip(big, widths))
        if any(len(echelon(frame)) != len(frame) for frame in first):
            continue
        change = []
        for n in big:
            cols = tuple(1 << j for j in range(n))
            for _ in range(n * 2):
                a, b = rng.sample(range(n), 2)
                cols = tuple(col ^ (cols[b] if i == a else 0) for i, col in enumerate(cols))
            change.append(cols)
        second = transport_tensor_frames(first, change)
        h = tensor_tag(t, change, big)
        assert recover_tensor_change(h, t, first, second, widths) == tuple(change)
        good += 1
    assert good > 210
    return len(covered), len(reps), changes, len(laws) * 16**3, good


def bits(word, size):
    return tuple((word >> i) & 1 for i in range(size))


def from_bits(word):
    return sum(v << i for i, v in enumerate(word))


def physical_tests():
    literal_reads = decisions = rescored = fields = 0
    printed = []
    # Genuine isomorphic graphs and a non-identity change of bases of a binary tensor.
    p = (1, 2, 0)
    g = 3
    h = rename(g, p)
    shape = (2, 2, 2)
    tensor = 129
    change = ((3, 2), (2, 3), (1, 3))
    tr = tensor_tag(tensor, change, shape)
    graphs_and_tensors = bits(g, 3) + bits(h, 3) + bits(tr, 8) + bits(tensor, 8)
    frame = (3, 6, 12)
    target = tuple(frame[p.index(i)] for i in range(3))
    tframe = ((3, 5), (1, 6), (7, 4))
    ttarget = transport_tensor_frames(tframe, change)
    for decorated, signs in product((False, True), (2, 6)):
        corners = tuple(tuple(i * v for i, v in enumerate(patt, 1)) for patt in product((-1, 1), repeat=3))
        claims = corners if signs == 2 else corners[:-1] + (corners[0],)
        payload = graphs_and_tensors + clause_payload(claims, 3)
        rows = pack_cycle(signs, 4, payload)
        bank = {}
        for size in range(6):
            for prefix in product((0, 1), repeat=size):
                post = printed_restriction(rows, 5, prefix)
                code, data, key = read_restriction(post, 4, 80, decorated)
                assert key == prefix and data == payload
                if not bank:
                    printed.append(code.printing.rows)
                # Parsing is prefix-specific; retain one shared physical table after verifying its metadata.
                if bank:
                    code.printing = bank[()][0].printing
                bank[key] = (code, data)
        physical = bank[()][0].printing
        thermal_bit = {patt: int(min(proper_loss(physical.printer.source(patt), z)
                                      for z in range(32)) == 0)
                       for patt in product((0, 1), repeat=2)}
        old = bank[()][0]
        truth = {prefix: int(any(old.leaf(prefix + tail)
                                 for tail in product((0, 1), repeat=5-len(prefix))))
                 for prefix in bank}
        for use_tensor in (False, True):
            def edge(prefix, bit):
                nonlocal literal_reads, fields
                result = []
                for node in (prefix, prefix + (bit,)):
                    code, data = bank[node]
                    side = len(node) % 2
                    if use_tensor:
                        offset = 6 + 8 * side
                        in_tensor = from_bits(data[offset:offset+8])
                        tag = tensor_tag(in_tensor, (tframe, ttarget)[side], (3, 3, 3))
                    else:
                        in_graph = from_bits(data[3*side:3*side+3])
                        tag = graph_tag(in_graph, (frame, target)[side], 4)
                    q, d = emit_tag(code, node, 1, 0, tag)
                    assert d[thermal_bit[q[:2]]] == truth[node]
                    assert physical.seed_from_rows(0, 4, lambda i: physical.row(q, i)) == q
                    literal_reads += physical.switch_count + 2
                    fields += 1
                    result.append((q, d))
                assert result[0][0] == result[1][0]
                return pair_relation(result[0][1], result[1][1])
            def decide(prefix):
                return decide_from_edges(5, old.leaf, edge, prefix)
            for prefix in bank:
                assert decide(prefix) == truth[prefix]
                decisions += 1
            word = verified_word(5, old.leaf, decide)
            assert (word is not None) == bool(truth[()])
            if word is not None:
                assert proper_loss(rows, from_bits(word)) == 0
                rescored += 1

        clauses = read_clauses(bank[()][1][len(graphs_and_tensors):], 3)
        assert clauses == claims
        zero_count = 0
        for t in range(1 << (3 + len(clauses))):
            residual = clause_residuals(clauses, 3, t)
            left, _ = emit_tag(old, (), 0, 0, residual)
            right, _ = emit_tag(old, (0,), 0, 0, 0)
            assert (left == right) == (residual == 0)
            if left == right:
                assert proper_loss(clauses, t & 7) == 0
                zero_count += 1
            assert physical.seed_from_rows(0, 4, lambda i: physical.row(left, i)) == left
            literal_reads += physical.switch_count + 2
        assert zero_count == int(signs == 6)
        for x in (0, 1, 2, 3):
            frames = ((x, 2),) * 3
            other = transport_tensor_frames(frames, change)
            left = guarded_tag(tensor_tag(tr, frames, (3, 3, 3)), frames, 0)
            right = guarded_tag(tensor_tag(tensor, other, (3, 3, 3)), other, 1)
            a, _ = emit_tag(old, (), 0, 1, left)
            b, _ = emit_tag(old, (0,), 0, 1, right)
            assert (a == b) == (x in (1, 3))
            for query in (a, b):
                assert physical.seed_from_rows(0, 4, lambda i: physical.row(query, i)) == query
                literal_reads += physical.switch_count + 2
        lin = affine_coupling((1, 2, 4), 7, (2, 4, 8, 0), 0)
        for tape in range(1 << lin.fair_bits):
            x, y = lin.tapes(tape, matched=True)
            l, _ = emit_tag(old, (), 1, 1, 7 ^ apply_columns((1, 2, 4), x))
            r, _ = emit_tag(old, (0,), 1, 1, apply_columns((2, 4, 8, 0), y))
            assert l == r
    return literal_reads, decisions, rescored, fields, printed


if __name__ == "__main__":
    print("Affine maps, coupled tape seeds, conditional outcomes and large agreement:", affine_tests())
    print("Quadratic writer tapes and extracted satisfying words:", quadratic_tests())
    print("Permutation-bank pairs, cubic graph tags, verified graph maps and largest unequal overlap:", graph_tests())
    print("Concise tensors, orbits, verified changes, complete frame laws and larger changes:", tensor_tests())
    print("Literal reads, root/restriction decisions, passing words, checked fields and full print sizes:", physical_tests())
