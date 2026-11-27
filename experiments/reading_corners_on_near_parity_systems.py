"""Exact checks for one-literal transcripts, syndrome recovery, and linear clone scopes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() % 2


def local_controls():
    cases = quantum = 0
    for w in range(8):
        for answer in range(4):
            # Unnormalized amplitude of the two-Hadamard output in the bit oracle model.
            phases = [0, w & 1, (w >> 1) & 1, ((w >> 2) & 1) ^ parity(w)]
            amplitude = sum((-1) ** (phase ^ parity(u & answer)) for u, phase in enumerate(phases))
            assert amplitude == 4 * (answer == w & 3)
            quantum += 1
        for b in range(2):
            normal = [p for p in range(8) if parity(p) != b]
            for choices in product(range(-1, 3), repeat=4):
                changed = normal[:]
                if w in normal:
                    slot = normal.index(w)
                    coordinate = max(choices[slot], 0)
                    changed[slot] ^= 7 ^ (1 << coordinate)
                assert w not in changed and all(parity(p) != b for p in changed)
                assert all(k < 0 or (p ^ v) & (1 << k) == 0 for k, p, v in zip(choices, normal, changed))
                for x in range(8):
                    assert (parity(x) != b) <= changed.count(x) + (w in normal)
                    cases += 1
    return cases, quantum


def trace(corners):
    """Both the next clause and its coordinate depend on earlier returned bits."""
    todo = list(range(len(corners)))
    positions, transcript, state = {}, [], 137
    while todo:
        index = todo.pop(state % len(todo))
        position = (state // 11 + index) % 3
        bit = (corners[index] >> position) & 1
        positions[index] = position
        transcript.append((index, position, bit))
        state = (7 * state + 3 * bit + index + 1) % 9847
    return positions, transcript


def solve(n, constraints):
    pivots = {}
    for mask, rhs in constraints:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask, rhs
                break
            full, bit = pivots[pivot]
            mask ^= full
            rhs ^= bit
        if not mask and rhs:
            raise AssertionError('inconsistent planted equations')
    word = 0
    for k in range(n):
        if k in pivots:
            mask, rhs = pivots[k]
            word |= (rhs ^ parity(mask & word)) << k
    return word


def basis(masks):
    pivots, result = {}, []
    for i, mask in enumerate(masks):
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = mask
                result.append(i)
                break
            mask ^= pivots[pivot]
    return result


def pattern(word, sites):
    return sum(((word >> i) & 1) << g for g, i in enumerate(sites))


def palettes(colors, size):
    # The projective lines on the 31 nonzero five-bit vectors contain each pair once.
    rng = Random(18017)
    lines = [list(t) for t in combinations(range(1, 32), 3) if t[0] ^ t[1] ^ t[2] == 0]
    assert len(lines) == 155 and colors * size <= len(lines)
    rng.shuffle(lines)
    for line in lines:
        rng.shuffle(line)
    groups = [lines[i*size:(i+1)*size] for i in range(colors)]
    all_pairs = [tuple(sorted(pair)) for group in groups for triple in group for pair in combinations(triple, 2)]
    assert len(all_pairs) == len(set(all_pairs))
    return groups


def box_control():
    # All 2^(3q) boxes, maximizing analytically over Z for each X and Y.
    q = 7
    triples = [(x, (x + 1) % q, (x + 3) % q) for x in range(q)]
    size = len(triples)
    worst = 0
    for x, y in product(range(1 << q), repeat=2):
        unit = x.bit_count() * y.bit_count() * size
        bias = [-unit] * q
        for i, j, k in triples:
            if (x >> i & 1) and (y >> j & 1):
                bias[k] += q**3
        worst = max(worst, sum(max(0, d) for d in bias), -sum(min(0, d) for d in bias))
    return 1 << (3*q), Fraction(worst, size*q**3)


def family_control():
    rng = Random(13063)
    n, q, size = 7, 31, 3
    scopes = [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6),
              (0, 5, 6), (0, 1, 6), (0, 1, 2), (1, 3, 5), (2, 4, 6)]
    masks = [sum(1 << v for v in scope) for scope in scopes]
    colors = []
    for i, mask in enumerate(masks):
        used = {c for j, c in enumerate(colors) if mask & masks[j]}
        colors.append(next(c for c in range(i+1) if c not in used))
    design = palettes(4 * (max(colors) + 1), size)
    row_basis = basis(masks)
    tests = projected = 0
    for w in range(1 << n):
        bad = {w % len(scopes), (3*w+1) % len(scopes)}
        b = [parity(w & mask) ^ (i in bad) for i, mask in enumerate(masks)]
        raw, normal, slots = [], [], []
        for i, scope in enumerate(scopes):
            groups = []
            wrong = [p for p in range(8) if parity(p) != b[i]]
            for j, p in enumerate(wrong):
                samples = []
                for triple in design[4*colors[i]+j]:
                    raw.append(tuple(q*v + t-1 for v, t in zip(scope, triple)))
                    samples.append(len(normal))
                    normal.append(p)
                groups.append(samples)
            slots.append(groups)
        pairs = [tuple(sorted(pair)) for scope in raw for pair in combinations(scope, 2)]
        assert len(pairs) == len(set(pairs))
        coordinates, original_trace = trace(normal)
        changed = normal[:]
        for i in bad:
            local = pattern(w, scopes[i])
            for group in slots[i]:
                if normal[group[0]] == local:
                    for slot in group:
                        changed[slot] ^= 7 ^ (1 << coordinates[slot])
        assert trace(changed)[1] == original_trace

        def inspect(i):
            missing = [normal[group[0]] for group in slots[i] if normal[group[0]] != changed[group[0]]]
            assert len(missing) <= 1
            return missing[0] if missing else None

        partial = solve(n, [(masks[i], b[i] ^ (inspect(i) is not None)) for i in row_basis])
        flags = {i for i, m in enumerate(masks) if parity(partial & m) != b[i]}
        assert flags == bad
        pins = [(1 << v, (inspect(i) >> g) & 1) for i in flags for g, v in enumerate(scopes[i])]
        decoded = solve(n, [(m, parity(partial & m)) for m in masks] + pins)
        lifted = sum(((decoded >> v) & 1) << (q*v+t) for v in range(n) for t in range(q))
        assert all(pattern(lifted, scope) != f for scope, f in zip(raw, changed))
        tests += 1

        for _ in range(4):
            clone_word = rng.getrandbits(n*q)
            frequencies = [((clone_word >> (q*v)) & ((1 << q) - 1)).bit_count() for v in range(n)]
            mean, deviation = Fraction(0), Fraction(0)
            for i, scope in enumerate(scopes):
                probs = []
                for p in range(8):
                    count = 1
                    for g, v in enumerate(scope):
                        count *= frequencies[v] if p >> g & 1 else q - frequencies[v]
                    probs.append(Fraction(count, q**3))
                mean += sum(probs[p] for p in range(8) if parity(p) != b[i]) / len(scopes)
                for group in slots[i]:
                    sample = Counter(pattern(clone_word, raw[j]) for j in group)
                    deviation = max(deviation, *(abs(Fraction(sample[p], size) - probs[p]) for p in range(8)))
            vraw = Fraction(sum(pattern(clone_word, t) == f for t, f in zip(raw, normal)), len(raw))
            eraw = Fraction(sum(parity(pattern(clone_word, t)) == parity(f) for t, f in zip(raw, normal)), len(raw))
            assert abs(vraw - mean/4) <= deviation and abs(eraw - mean) <= 4 * deviation
            loss = sum(pattern(clone_word, t) == f for t, f in zip(raw, changed))
            assert vraw <= Fraction(loss + size * len(bad), len(raw))
            projected += 1
    return tests, projected, len(raw), len(row_basis)


if __name__ == '__main__':
    cases, amplitudes = local_controls()
    print(f'{cases} local transcript/loss comparisons, {amplitudes} exact quantum amplitudes')
    boxes, discrepancy = box_control()
    print(f'{boxes} boxes on seven indices, exact maximum discrepancy {discrepancy}')
    decodes, projections, clauses, rank = family_control()
    print(f'{decodes} exact adaptive transcripts and syndrome decodes on {clauses} linear clauses')
    print(f'{projections} exact clone-law comparisons; base rank {rank}')
