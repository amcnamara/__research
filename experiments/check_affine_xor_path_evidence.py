"""Verify ternary affine syndrome evidence for signed three-literal clauses."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_physical_gate_graph import body_fixture
from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, Group
from physical_xor_parent_law import decode_gate_body


def evidence_scopes(clauses):
    """Yield signed checks on sparse indices in the printed seven-syndrome order."""
    previous = {}
    for c, clause in enumerate(clauses):
        for subsets in ((3, 5, 6), (1, 6, 7), (2, 5, 7), (4, 3, 7)):
            yield tuple(7*c + subset - 1 for subset in subsets), 1
        for j, literal in enumerate(clause):
            single = 7*c + (1 << j) - 1
            if abs(literal) in previous:
                other, other_neg = previous[abs(literal)]
                yield (other, single), other_neg ^ (literal < 0)
            previous[abs(literal)] = (single, literal < 0)


def evidence_rows(clauses):
    """Masks address seven path-edge syndromes per old clause, in subset order."""
    return [(sum(1 << i for i in scope), rhs) for scope, rhs in evidence_scopes(clauses)]


def encode(clauses, assignment):
    code = 0
    for c, clause in enumerate(clauses):
        truth = sum((assignment[abs(lit)] ^ (lit < 0)) << j for j, lit in enumerate(clause))
        for subset in range(1, 8):
            code |= (1 ^ ((truth & subset).bit_count() % 2)) << (7*c + subset - 1)
    return code


def decode(clauses, code):
    assignment = {}
    for c, clause in enumerate(clauses):
        for j, literal in enumerate(clause):
            single = (code >> (7*c + (1 << j) - 1)) & 1
            value = 1 ^ single ^ (literal < 0)
            assert assignment.setdefault(abs(literal), value) == value
    return assignment


def direct_loss(clauses, assignment):
    return sum(not any(assignment[abs(lit)] == (lit > 0) for lit in clause) for clause in clauses)


def satisfies(rows, word):
    return all((word & mask).bit_count() % 2 == rhs for mask, rhs in rows)


def image_cases():
    for shape in ((1, 2, 3), (1, 1, 2), (1, 1, 1)):
        for signs in product((-1, 1), repeat=3):
            yield (tuple(x*s for x, s in zip(shape, signs)),)
    yield ((1, 2, 3), (-1, -2, -3))
    yield ((-5, 5, 2), (2, -5, -2))
    yield ((1, 1, 1), (-1, -1, -1))
    yield ((2, -3, -5), (7, -3, 5))


def exact_images():
    tested = 0
    for clauses in image_cases():
        variables = sorted({abs(lit) for row in clauses for lit in row})
        rows = evidence_rows(clauses)
        assert len(rows) == 7*len(clauses)-len(variables)
        counts = Counter(j for mask, _ in rows for j in range(mask.bit_length()) if mask >> j & 1)
        assert all(mask.bit_count() in (2, 3) for mask, _ in rows)
        assert max(counts.values()) <= 3
        expected = set()
        for values in product(BITS, repeat=len(variables)):
            assignment = dict(zip(variables, values))
            word = encode(clauses, assignment)
            assert decode(clauses, word) == assignment
            assert word.bit_count() == 3*len(clauses) + 4*direct_loss(clauses, assignment)
            expected.add(word)
        candidates = 1 << (7*len(clauses))
        assert {w for w in range(candidates) if satisfies(rows, w)} == expected
        assert len(expected) == 1 << len(variables)
        tested += candidates
    return tested


def printed_path():
    clauses = ((-1, 2, -1), (2, 1, -3))
    k = 7*len(clauses)
    edges = [(i, i+1) for i in range(k) for _ in range(24)]
    printed, metadata, parents = body_fixture(k+1, edges, None, 1, 1, 811)
    body = decode_gate_body(printed, 2, 11)
    neighbors = {frozenset(pair): i for i, pair in enumerate(zip(parents, parents[1:]))}
    blocks = [[] for _ in range(k)]
    for group, reads, ids in zip(body.stage.base.groups, body.stage.reads, body.work_ids):
        if group.kind == "copy":
            scope = frozenset(body.parent_ids[i] for i in reads)
            assert scope == frozenset(metadata[ids[0]][0]) and group.table == (0, 1, 1, 0)
            blocks[neighbors[scope]].append(ids[0])
    assert all(len(block) == 24 for block in blocks)
    assert set(metadata) == {v for block in blocks for v in block}
    block_masks = [sum(1 << v for v in block) for block in blocks]
    rows = evidence_rows(clauses)
    raw_rows = [(sum(block_masks[i] for i in range(k) if mask >> i & 1), rhs) for mask, rhs in rows]
    assert all(raw.bit_count() == 24*small.bit_count() for (raw, _), (small, _) in zip(raw_rows, rows))

    rng = Random(851)
    checked = 0
    for values in product(BITS, repeat=3):
        code = encode(clauses, dict(zip((1, 2, 3), values)))
        raw = 0
        for i, block in enumerate(blocks):
            local = rng.getrandbits(23)
            local |= ((local.bit_count() ^ (code >> i)) & 1) << 23
            raw |= sum(((local >> j) & 1) << v for j, v in enumerate(block))
        for delta in [0] + [1 << block[0] for block in blocks]:
            word = raw ^ delta
            projected = sum(((word & mask).bit_count() % 2) << i for i, mask in enumerate(block_masks))
            assert satisfies(raw_rows, word) == satisfies(rows, projected) == (delta == 0)
            if delta == 0:
                assert decode(clauses, projected) == dict(zip((1, 2, 3), values))
            checked += 1
    return len(printed), len(metadata), len(raw_rows), checked


def homogeneous_checks():
    checks = 0
    for lam, phase in product((Fraction(1, 16), Fraction(1, 2**96)), BITS):
        p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
        even, odd = (sum(comb(24, j)*p**j*(1-p)**(24-j) for j in range(bit, 25, 2))
                     for bit in BITS)
        assert even + odd == 1 and even - odd == (1-2*p)**24
        ratio = odd/even
        if lam <= Fraction(1, 2**96):
            assert 0 < ratio < 49*lam
        for clauses in image_cases():
            variables = sorted({abs(lit) for row in clauses for lit in row})
            masses, losses = [], []
            for values in product(BITS, repeat=len(variables)):
                assignment = dict(zip(variables, values))
                weight = encode(clauses, assignment).bit_count()
                mass = even**(7*len(clauses)-weight) * odd**weight
                loss = direct_loss(clauses, assignment)
                assert mass == even**(4*len(clauses)) * odd**(3*len(clauses)) * ratio**(4*loss)
                masses.append(mass)
                losses.append(loss)
            if 0 in losses:
                bad = sum(mass for mass, loss in zip(masses, losses) if loss)
                assert bad/sum(masses) <= (2**len(variables)-1)*ratio**4
            else:
                assert all(loss > 0 for loss in losses)
            checks += len(masses)
    return checks


def gap_threshold_checks():
    # With m=32, one failure still passes. Two failures hit the NO threshold.
    yes = ((1, -1, 2),)*21 + ((1, 1, 1),)*8 + ((2, 2, 2),) + ((3, 3, 3),)*2
    no = ((1, 1, 1),)*16 + ((-1, -1, -1),)*16
    checks = 0
    for clauses in (yes, no):
        m = len(clauses)
        variables = sorted({abs(lit) for row in clauses for lit in row})
        loss_counts = Counter()
        for values in product(BITS, repeat=len(variables)):
            assignment = dict(zip(variables, values))
            loss = direct_loss(clauses, assignment)
            assert encode(clauses, assignment).bit_count() == 3*m + 4*loss
            loss_counts[loss] += 1
        for phase in BITS:
            lam = Fraction(1, 2**96)
            p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
            bias = (1-2*p)**24
            ratio = (1-bias)/(1+bias)
            masses = {v: count*ratio**(4*v) for v, count in loss_counts.items()}
            failed = sum(mass for v, mass in masses.items() if 16*v >= m)
            if clauses == yes:
                assert all(loss_counts[v] > 0 for v in (0, 1, 2))
                assert failed <= sum(masses.values()) * (2**len(variables) * ratio**(m//4))
            else:
                assert failed == sum(masses.values())
            checks += 1
    return checks


def scaled_add(first, second, sign):
    return [[x + sign*y for x, y in zip(row, other)] for row, other in zip(first, second)]


def native_evidence():
    """Two copies per edge, fixed parents, all private gates and boundary colors summed."""
    clauses = ((-1, 2, 1),)
    rows = evidence_rows(clauses)
    allowed = [word for word in range(128) if satisfies(rows, word)]
    assert len(allowed) == 4
    # Disperse the 21 private letters within each packet. Put the exceptional spacer last.
    order = list(range(21))
    Random(931).shuffle(order)
    transfer = {(c, d): mul(private(c, False), bridge(1, d)) for c, d in product(BITS, repeat=2)}
    probe = {b: mul(private(b, True), bridge(1, 1)) for b in BITS}
    for phase in BITS:
        groups = []
        for relation in BITS:
            gate = Group("copy", (0,)*5, tuple(product(BITS, repeat=5)), (0, relation))
            sums = [[[0]*3 for _ in range(3)] for _ in BITS]
            for word in gate.words:
                labels = gate.controls((phase,), word)
                mats = [transfer[labels[j], 0] for j in order]
                value = mats[0]
                for matrix in mats[1:]:
                    value = mul(value, matrix)
                sums[word[0]] = scaled_add(sums[word[0]], value, 1)
            groups.append(sums)
        blocks = [groups[i % 2] for i in range(7)]
        parity_tables = [tuple(scaled_add(mul(t[0], t[z]), mul(t[1], t[1 ^ z]), 1) for z in BITS)
                         for t in blocks]
        direct = sum(trace_chain([table[w >> i & 1] for i, table in enumerate(parity_tables)] + [probe[phase]])
                     for w in allowed)
        signed_sum = 0
        for selected in range(1 << len(rows)):
            mask = rhs = 0
            for j, (row, constant) in enumerate(rows):
                if selected >> j & 1:
                    mask ^= row
                    rhs ^= constant
            factors = []
            for i, t in enumerate(blocks):
                char = scaled_add(t[0], t[1], (-1)**(mask >> i & 1))
                factors.extend((char, char))
            signed_sum += (-1)**rhs * trace_chain(factors + [probe[phase]])
        assert signed_sum == (1 << len(rows))*direct and direct > 0
    return 2*len(allowed), 2*(1 << len(rows))


if __name__ == "__main__":
    print(f"{exact_images():,} exhaustive syndrome candidates across {len(list(image_cases()))} signed formulas")
    rows, bits, checks, words = printed_path()
    print(f"{rows:,} dispersed physical rows, {bits} named outputs, {checks} expanded affine rows, {words} fiber checks")
    print(f"{homogeneous_checks()} exact assignment weights and phase passing comparisons")
    print(f"{gap_threshold_checks()} exact YES/NO probabilities at the strict m/16 threshold")
    direct, transformed = native_evidence()
    print(f"{direct} allowed native counts and {transformed} signed contractions on the two-copy control")
