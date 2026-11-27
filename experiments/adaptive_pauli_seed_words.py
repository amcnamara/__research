"""Affine seed laws and exact projective controls for adaptive Pauli readout."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product


def parity(value):
    return value.bit_count() & 1


def label(word):
    x = sum((c in 'XY') << j for j, c in enumerate(word))
    z = sum((c in 'ZY') << j for j, c in enumerate(word))
    return x | (z << 2)


def anti(a, b):
    return parity((a & (b >> 2)) ^ (b & (a >> 2)))


def multiply(left, right):
    """Product of commuting canonical Hermitian Paulis with affine signs."""
    a, s = left
    b, t = right
    assert not anti(a, b)

    def phase(k):
        return ((k & 3) & (k >> 2)).bit_count()

    exponent = (phase(a) + phase(b) + 2 * parity((a >> 2) & b) - phase(a ^ b)) % 4
    assert exponent % 2 == 0
    return a ^ b, s ^ t ^ (exponent // 2)


def span_sign(rows, target):
    pivots = {}
    for row in rows:
        while row[0]:
            pos = row[0].bit_length()
            if pos not in pivots:
                pivots[pos] = row
                break
            row = multiply(row, pivots[pos])
    remain, sign = target, 0
    while remain:
        pos = remain.bit_length()
        if pos not in pivots:
            return None
        remain, sign = multiply((remain, sign), pivots[pos])
    return sign


def conjugate(row, operation):
    k, sign = row
    gate, j = operation[:2]
    x, z = (k >> j) & 1, (k >> (2 + j)) & 1
    if gate == 'H':
        k ^= ((x ^ z) << j) | ((x ^ z) << (2 + j))
        sign ^= x & z
    elif gate == 'S':
        k ^= x << (2 + j)
        sign ^= x & z
    elif gate == 'X':
        sign ^= z
    elif gate == 'CNOT':
        target = operation[2]
        xt, zt = (k >> target) & 1, (k >> (2 + target)) & 1
        sign ^= x & zt & (xt ^ z ^ 1)
        k ^= (x << target) | (zt << (2 + j))
    else:
        raise ValueError(gate)
    return k, sign


def fixed_forms(tape):
    rows, forms = [], []
    for op in tape:
        if op[0] != 'M':
            rows = [conjugate(row, op) for row in rows]
            continue
        k, neg = label(op[1]), op[2]
        conflicting = [i for i, (v, _) in enumerate(rows) if anti(v, k)]
        sign = None if conflicting else span_sign(rows, k)
        if sign is not None:
            forms.append(sign ^ neg)
            continue
        fresh = 1 << (len(forms) + 1)
        forms.append(fresh)
        if conflicting:
            old = rows[conflicting[0]]
            for i in conflicting[1:]:
                rows[i] = multiply(rows[i], old)
            rows[conflicting[0]] = k, fresh ^ neg
        else:
            rows.append((k, fresh ^ neg))
    return tuple(forms)


def mul(a, b):
    bt = tuple(zip(*b))
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in bt) for row in a)


def diag_ident(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


IDENTITY = diag_ident(8)


@lru_cache(None)
def real_matrix(op):
    """Integer realification on two qubits. H is scaled by sqrt(2)."""
    entries = [[0] * 8 for _ in range(8)]
    for s in range(4):
        gate, a = op[:2]
        if gate == 'M':
            k = label(a)
            exponent = a.count('Y') + 2 * (parity((k >> 2) & s) ^ op[2])
            terms = [(s ^ (k & 3), exponent)]
        elif gate == 'S':
            terms = [(s, (s >> a) & 1)]
        elif gate == 'H':
            low = s & ~(1 << a)
            terms = [(low, 0), (low | (1 << a), 2 * ((s >> a) & 1))]
        elif gate == 'X':
            terms = [(s ^ (1 << a), 0)]
        elif gate == 'CNOT':
            terms = [(s ^ (((s >> a) & 1) << op[2]), 0)]
        else:
            raise ValueError(gate)
        for out, exponent in terms:
            for i in (0, 1):
                phase = (exponent + i) % 4
                entries[out + 4 * (phase % 2)][s + 4 * i] += (1, -1)[phase // 2]
    return tuple(map(tuple, entries))


def direct_distribution(tape):
    states = {0: (IDENTITY, 8)}
    length = 0
    for op in tape:
        measured = op[0] == 'M'
        unit = real_matrix(op)
        next_states = {}
        for bit in range(2 if measured else 1):
            if measured:
                sign = 1 - 2 * bit
                action = tuple(tuple(IDENTITY[i][j] + sign * unit[i][j] for j in range(8))
                               for i in range(8))
                scale = 4
            else:
                action = unit
                scale = 2 if op[0] == 'H' else 1
            transpose = tuple(zip(*action))
            for word, (rho, denominator) in states.items():
                updated = mul(mul(action, rho), transpose)
                if any(updated[i][i] for i in range(8)):
                    next_states[word | (bit << length)] = updated, denominator * scale
        states = next_states
        length += measured
    result = {word: Fraction(sum(rho[i][i] for i in range(8)), denominator)
              for word, (rho, denominator) in states.items()}
    assert sum(result.values()) == 1
    return result


def rank_mass(equations):
    """Equations are affine masks with the constant in bit zero, all set to zero."""
    pivots = {}
    for eq in equations:
        while eq > 1:
            i = eq.bit_length()
            if i not in pivots:
                pivots[i] = eq
                break
            eq ^= pivots[i]
        if eq == 1:
            return Fraction(0)
    return Fraction(1, 1 << len(pivots))


def compose(forms, mask, rhs):
    result = rhs
    while mask:
        bit = mask & -mask
        result ^= forms[bit.bit_length() - 1]
        mask ^= bit
    return result


def ranks_for_leaf(forms, conditions):
    good = []
    bad = []
    for rows, passed in conditions:
        system = [compose(forms, mask, rhs) for mask, rhs in rows]
        if passed:
            good.extend(system)
        else:
            bad.append(system)
    terms = [(1, tuple(good))]
    for failed in bad:
        terms += [(-coef, eqs + tuple(failed)) for coef, eqs in terms]
    return terms


def complies(word, conditions):
    return all(all(parity(word & mask) == rhs for mask, rhs in rows) == passed
               for rows, passed in conditions)


def M(word, neg=0):
    return 'M', word, neg


def feedback_tree():
    prefix = (M('ZI'), M('IZ'), M('ZZ'))
    # With u,v in the first slots and u XOR v in slot 2 this is u AND v.
    root = ((0b101, 1), (0b110, 1))
    following = (M('ZI'), ('H', 0), ('S', 0), ('CNOT', 0, 1), M('YX'), M('ZI'))
    second = ((0b100011, 0),)
    leaves = []
    for b, c in product((False, True), repeat=2):
        tape = prefix + ((('X', 0),) if b else ()) + following + (M('ZI', int(c)),)
        leaves.append((tape, ((root, b), (second, c))))
    return leaves


def first_failure(length):
    count = length + 2
    prefix = tuple(M('XI' if i % 2 == 0 else 'ZI') for i in range(count))
    checks = [((0b11, 0), ((1 << (j + 3)) - 1, j & 1)) for j in range(length)]
    leaves = []
    for first in range(length + 1):
        conditions = [(rows, True) for rows in checks[:first]]
        if first < length:
            conditions.append((checks[first], False))
        # Read out the branch index, masked by the final prefix bit.
        tape = prefix + tuple(M(prefix[-1][1], (first >> k) & 1)
                              for k in range(length.bit_length()))
        leaves.append((tape, conditions))
    return leaves


def exact_control(leaves, scopes):
    compiled = []
    actual = Counter()
    for tape, conditions in leaves:
        forms = fixed_forms(tape)
        length = len(forms)
        law = direct_distribution(tape)
        enum = Counter()
        for seed in range(1 << length):
            word = sum(parity(form & (1 | seed << 1)) << i for i, form in enumerate(forms))
            enum[word] += Fraction(1, 1 << length)
        assert dict(enum) == law
        actual.update({word: mass for word, mass in law.items() if complies(word, conditions)})
        compiled.append((forms, ranks_for_leaf(forms, conditions)))
    assert sum(actual.values()) == 1

    @lru_cache(None)
    def mass(pins):
        total = Fraction()
        for forms, terms in compiled:
            fixed = tuple(forms[i] ^ bit for i, bit in pins)
            for weight, eqs in terms:
                total += weight * rank_mass(eqs + fixed)
        return total

    def loss(word):
        return sum(all((word >> i) & 1 == bit for i, bit in pattern) for pattern in scopes)

    def score_times_mass(pins):
        return sum(mass(tuple(sorted(pins + pattern))) for pattern in scopes)

    comparisons = 0
    for stop in range(length + 1):
        for prefix in range(1 << stop):
            pins = tuple((i, (prefix >> i) & 1) for i in range(stop))
            matches = [(w, p) for w, p in actual.items() if w % (1 << stop) == prefix]
            assert mass(pins) == sum(p for _, p in matches)
            if matches:
                assert score_times_mass(pins) == sum(p * loss(w) for w, p in matches)
            comparisons += 1
    # A nonprefix parity pin and inconsistent / repeated literal evidence.
    for rhs in (0, 1):
        oblique = sum(weight * rank_mass(eqs + (compose(forms, (1 << length) - 1, rhs),))
                      for forms, terms in compiled for weight, eqs in terms)
        assert oblique == sum(p for w, p in actual.items() if parity(w) == rhs)
    assert mass(((0, 0), (0, 1))) == 0
    assert mass(((0, 0), (0, 0))) == mass(((0, 0),))

    pins = ()
    initial = score_times_mass(pins)
    for i in range(length):
        options = [pins + ((i, bit),) for bit in (0, 1)]
        viable = [p for p in options if mass(p)]
        pins = min(viable, key=lambda p: score_times_mass(p) / mass(p))
    pick = sum(bit << i for i, bit in pins)
    assert pick in actual and loss(pick) <= initial
    return actual, comparisons, initial, loss(pick)


if __name__ == '__main__':
    fixed = (M('XX'), M('ZZ'), M('YY'), M('YY', 1), ('H', 1), ('S', 0),
             ('CNOT', 0, 1), M('YZ'), M('IX'), M('YY'), M('IZ'))
    control = ((fixed, ()),)
    law, p0, initial0, loss0 = exact_control(control, (((0, 0), (1, 1), (4, 0)),))
    assert all(((w >> 2) & 1) == (1 ^ (w & 1) ^ ((w >> 1) & 1)) for w in law)
    tree = feedback_tree()
    scopes = (((0, 0), (3, 0), (6, 0)), ((1, 1), (4, 0), (5, 1)),
              ((2, 1), (3, 1), (6, 1)), ((0, 1), (1, 0), (5, 0)))
    law, p1, initial1, loss1 = exact_control(tree, scopes)
    assert all((w >> 3) & 1 == (w & 1) * (1 ^ ((w >> 1) & 1)) for w in law)
    assert all((w >> 3) & 1 == (w >> 4) & 1 for w in law)
    assert {w & 3 for w in law} == set(range(4))
    chain = first_failure(5)
    scopes = (((0, 0), (7, 0), (8, 0)), ((2, 1), (3, 1), (9, 1)),
              ((1, 1), (8, 1), (9, 1)))
    chain_law, p2, initial2, loss2 = exact_control(chain, scopes)
    counts = []
    for tape, conditions in chain:
        counts.append(sum(m for w, m in chain_law.items() if complies(w, conditions)))
        assert len(ranks_for_leaf(fixed_forms(tape), conditions)) <= 2
    assert all(counts) and sum(counts) == 1
    print(f'Exact matrix/tableau laws and pinned scores matched at {p0+p1+p2} prefixes.')
    print(f'Nonlinear feedback mean {initial1}, greedy loss {loss1}; '
          f'first-failure mean {initial2}, greedy loss {loss2}.')
    print('First-failure leaf probabilities:', ', '.join(map(str, counts)))
