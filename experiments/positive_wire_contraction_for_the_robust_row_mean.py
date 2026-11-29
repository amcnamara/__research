"""Recover the old clauses of the registered print and certify its full thermal row score."""

from fractions import Fraction
from itertools import batched, product
from math import prod

from boolean_gates_in_four_lift_matchings import EVEN
from matching_errors_in_four_lift_quartets import TwinDifferences


def registered_source_rows(microscopic, decorated):
    """Recover each signed ordinary clause from its ordered five-row junction paths."""
    stride = 7 if decorated else 5
    for block in batched(microscopic, 3*stride+4, strict=True):
        yield tuple(block[j*stride+4][0] for j in range(3))


def registered_parities(ordinary):
    """Read the four forbidden corners on each printed raw scope."""
    for group in batched(ordinary, 4, strict=True):
        sites = tuple(map(abs, group[0]))
        if any(tuple(map(abs, row)) != sites for row in group):
            raise ValueError("parity orbit has different scopes")
        corners = {sum(int(v < 0) << i for i, v in enumerate(row)) for row in group}
        wrong = {v.bit_count() % 2 for v in corners}
        if len(corners) != 4 or len(wrong) != 1:
            raise ValueError("expected four wrong corners of one parity")
        yield sites, 1-wrong.pop()


def recover_source(parities):
    """Read numbered twin pairs, four crossing groups per gate, and original clause order."""
    clean, odd = [], []
    maximum = -1
    for group in batched(parities, 4, strict=True):
        key = tuple((v-1)//2 for v in group[0][0])
        maximum = max(maximum, *key)
        rhs = 0
        for address, (sites, bit) in zip(EVEN, group):
            if sites != tuple(2*f+1+(address >> j & 1) for j, f in enumerate(key)):
                raise ValueError("wrong numbered quartet")
            rhs |= bit << address
        if rhs:
            odd.append((key, rhs))
        else:
            clean.append(key)
    wires = TwinDifferences(maximum+1)
    for a, b, c in clean:
        wires.relate(a, b, 0)
        wires.relate(a, c, 0)
    gates = []
    reference = None
    for block in batched(odd, 4, strict=True):
        roots = [tuple(wires.find(f)[0] for f in key) for key, _ in block]
        ref, other, z = roots[0]
        x, y = roots[2][0], roots[1][1]
        charges = tuple(rhs for _, rhs in block)
        if (ref != other or (reference is not None and ref != reference) or
                roots != [(ref, ref, z), (ref, y, z), (x, ref, z), (x, y, z)] or
                charges not in ((32, 1, 1, 1), (32 ^ 105, 1, 1, 1))):
            raise ValueError("crossings do not form a registered gate")
        gates.append((x, y, z, int(charges[0] != 32)))
        reference = ref
    clauses, pending, names = [], [], {}
    for gate in gates:
        pending.append(gate)
        if gate[2] != reference:
            continue
        if not 2 <= len(pending) <= 5:
            raise ValueError("invalid clause gate count")
        x, y, carry, c = pending[-2]
        joined, z, _, final_c = pending[-1]
        if c or final_c or joined != carry:
            raise ValueError("invalid final conjunction")
        inverse = {out: a for a, b, out, flag in pending[:-2] if a == b and flag}
        if len(inverse) != len(pending)-2:
            raise ValueError("invalid private negation")
        row = []
        for signal in (x, y, z):
            raw = inverse.get(signal, signal)
            name = names.setdefault(raw, len(names)+1)
            row.append(name if signal in inverse else -name)
        if len(set(map(abs, row))) != 3:
            raise ValueError("expected a proper original clause")
        clauses.append(tuple(row))
        pending = []
    if pending or not clauses:
        raise ValueError("unfinished source clause")
    return clauses, len(gates), 4*(len(clean)+len(odd))


def gate_factors(rho):
    r = rho**2
    return 1+6*r*r+r**4, 4*r*(1+r*r)


def clause_flags(clause, values):
    """Count auxiliary truth assignments by number of failed logical gates."""
    positive = [i for i, v in enumerate(clause) if v > 0]
    counts = [0]*(3+len(positive))
    for flips in product((0, 1), repeat=1+len(positive)):
        false_bits = [values[abs(v)] ^ int(v > 0) for v in clause]
        for index, flip in zip(positive, flips[:-1], strict=True):
            false_bits[index] ^= flip
        carry = (false_bits[0] & false_bits[1]) ^ flips[-1]
        counts[sum(flips) + (carry & false_bits[2])] += 1
    return counts


def contract(clauses, order, q=None):
    """Minimize old loss with a backtrace, or sum the positive logical clause factors at q."""
    names = {abs(v) for row in clauses for v in row}
    order = tuple(order)
    if set(order) != names or len(order) != len(names):
        raise ValueError("order must list each original variable once")
    initial = {}
    for row in clauses:
        scope = tuple(sorted(map(abs, row)))
        if scope not in initial:
            initial[scope] = {bits: int(q is not None) for bits in product((0, 1), repeat=3)}
        table = initial[scope]
        for bits in table:
            word = dict(zip(scope, bits))
            if q is None:
                table[bits] += int(not any(word[abs(v)] ^ (v < 0) for v in row))
            else:
                table[bits] *= sum(n*q**j for j, n in enumerate(clause_flags(row, word)))
    factors = list(initial.items())
    trace = []
    peak = 0
    for v in order:
        local = [(s, t) for s, t in factors if v in s]
        factors = [(s, t) for s, t in factors if v not in s]
        scope = tuple(sorted({i for s, _ in local for i in s} - {v}))
        peak = max(peak, len(scope))
        table, choices = {}, {}
        for bits in product((0, 1), repeat=len(scope)):
            word = dict(zip(scope, bits))
            options = []
            for bit in (0, 1):
                word[v] = bit
                terms = (values[tuple(word[i] for i in sites)] for sites, values in local)
                options.append(sum(terms) if q is None else prod(terms))
            if q is None:
                choices[bits] = int(options[1] < options[0])
                table[bits] = min(options)
            else:
                table[bits] = sum(options)
        factors.append((scope, table))
        if q is None:
            trace.append((v, scope, choices))
    if q is not None:
        return prod(t[()] for _, t in factors), peak
    word = {}
    for v, scope, choices in reversed(trace):
        word[v] = choices[tuple(word[i] for i in scope)]
    return sum(t[()] for _, t in factors), word, peak


def row_estimate(m, gates, rows, minimum):
    """Certified at either registered native strength, given the old minimum."""
    baseline = Fraction(4*gates+2*minimum, rows)
    radius = (m + Fraction(4, 3)*minimum)/(497*rows) + Fraction(1, 1 << 124)
    return baseline + radius, radius


def estimate_numbered(parities, order=None):
    clauses, gates, rows = recover_source(parities)
    names = sorted({abs(v) for row in clauses for v in row})
    cost, word, width = contract(clauses, names if order is None else order)
    estimate, radius = row_estimate(len(clauses), gates, rows, cost)
    return estimate, radius, clauses, word, width
