"""Exact checks for homogeneous gate packets and their selector proposal."""

from fractions import Fraction
from itertools import product
from math import prod

from interior_selector_marginal import A, W, bridge, mul, private, trace_chain


def words(n):
    return product((0, 1), repeat=n)


def clause_private_weights(phase, literal_values, penalty):
    """Evaluate both auxiliary bits on the four guard clauses and the final clause."""
    first, second, third = literal_values
    weights = []
    for aux in (0, 1):
        local = (phase, 1 - first, aux)
        violations = sum(local == (t, n, 1 - (t & n)) for t, n in words(2))
        violations += (aux, second, third) == (1, 0, 0)
        weights.append(penalty**violations)
    return weights


def clause_weight(phase, literal_values, penalty):
    return sum(clause_private_weights(phase, literal_values, penalty))


def packet_weight(table, phase, out, u, v, penalty):
    weight = 1
    for a, b in words(2):
        forbidden_output = 1 - table[2*a + b]
        literals = (out != forbidden_output, u != a, v != b)
        weight *= clause_weight(phase, literals, penalty)
    return weight


def check_packets(penalty):
    match = (1 + penalty**2) * (1 + penalty)**3
    odds = 2*penalty / (1 + penalty**2)
    checked = 0
    for table in words(4):
        for phase, out, u, v in words(4):
            failed = out != table[2*u + v]
            assert packet_weight(table, phase, out, u, v, penalty) == (
                match * odds**(phase * failed))
            checked += 1
    return checked


def value(literal, word):
    bit = word[abs(literal) - 1]
    return bit if literal > 0 else 1 - bit


def check_padding(penalty):
    literals = (-3, -2, -1, 1, 2, 3)
    common = (1 + penalty**2) * (1 + penalty)**3
    odds = 2*penalty / (1 + penalty**2)
    checked = 0
    for first, second, third in product(literals, repeat=3):
        clauses = [(first, second, third)]
        for tail in ((-second, third), (second, -third), (-second, -third)):
            clauses.append((-tail[0], *tail))
        for word in words(3):
            rows = [tuple(value(lit, word) for lit in clause) for clause in clauses]
            assert all(any(row) for row in rows[1:])
            assert sum(row[1:] == (0, 0) for row in rows) == 1
            for phase in (0, 1):
                direct = prod(clause_weight(phase, row, penalty) for row in rows)
                assert direct == common * odds**(phase * (not any(rows[0])))
                checked += 1
    return checked


def check_shared_dag(penalty):
    # The first output feeds both later gates. The second output also feeds the last.
    gates = (
        ((0, 0, 0, 1), 0, 1),  # x2 = x0 AND x1
        ((0, 1, 1, 0), 2, 1),  # x3 = x2 XOR x1
        ((1, 0, 0, 0), 2, 3),  # x4 = NOR(x2, x3)
    )
    match = (1 + penalty**2) * (1 + penalty)**3
    odds = 2*penalty / (1 + penalty**2)
    checked = 0
    for opposite in (False, True):
        for phase in (0, 1):
            direct = {}
            proposal = {}
            for word in words(5):
                weight = 1 if phase else penalty**sum(word)
                prob = Fraction(1, 4) if phase else weight / (1 + penalty)**5
                failed_clauses = 0
                for output, (table, left, right) in enumerate(gates, 2):
                    other = tuple(1 - bit for bit in table) if opposite else table
                    out, u, v = word[output], word[left], word[right]
                    weight *= packet_weight(table, phase, out, u, v, penalty)
                    weight *= packet_weight(other, phase, out, u, v, penalty)
                    failures = (out != table[2*u + v]) + (out != other[2*u + v])
                    failed_clauses += failures
                    if phase:
                        row_sum = 2*odds if opposite else 1 + odds**2
                        prob *= odds**failures / row_sum
                if opposite:
                    assert failed_clauses == len(gates)
                direct[word] = weight
                proposal[word] = prob
            partition = sum(direct.values())
            if phase:
                row_sum = 2*odds if opposite else 1 + odds**2
                assert partition == 4 * (match**2 * row_sum)**len(gates)
            else:
                assert partition == (1 + penalty)**5 * match**(2*len(gates))
            assert sum(proposal.values()) == 1
            assert all(proposal[w] == direct[w]/partition for w in direct)
            checked += len(direct)
    return checked


def check_tilt(penalty):
    # Two residual clauses share x1 and x2. Padding makes their weight a function
    # of the joint violation count, relative to the original gate proposal.
    odds = 2*penalty / (1 + penalty**2)
    errors = odds / (1 + odds)
    clauses = ((-1, 2, 3), (1, -2, -3))
    proposal = {}
    weights = {}
    for word in words(3):
        a, b, out = word
        failed_gate = out != (a & b)
        proposal[word] = (errors if failed_gate else 1-errors) / 4
        failures = sum(not any(value(lit, word) for lit in c) for c in clauses)
        weights[word] = proposal[word] * odds**failures
    norm = sum(weights.values())
    relative_moment = sum((weight/norm)**2 / proposal[w] for w, weight in weights.items())
    assert sum(proposal.values()) == 1
    assert 1 < relative_moment <= odds**(-len(clauses))
    return relative_moment


def check_physical_lift():
    # Two selector sites, one shared Boolean bit, two work clauses, and both
    # implication directions per copy of the selector equality. Exact transfer
    # sums every ternary spin. Drawing the ring conditional on the Boolean
    # sample gives this same likelihood ratio on the full spin configuration.
    coupling = 3
    spacer = 2
    penalty = Fraction(15*A+3, 15*A+5)
    fugacity = penalty**(coupling-1)
    rho = Fraction(W**spacer+2, W**spacer-1)

    def work(t, x):
        return (t[0] or not x, t[1] or x)

    def homogeneous(b, x):
        return penalty**work((b, b), x).count(0)

    z = [sum(homogeneous(b, x) for x in (0, 1)) for b in (0, 1)]
    assert z == [2*penalty, 2]
    physical = {}
    proposed = {}
    for t in words(2):
        for x in (0, 1):
            equality = (not t[0] or t[1], not t[1] or t[0])
            controls = (*work(t, x), *(equality*coupling), t[0])
            factors = []
            for i, control in enumerate(controls):
                probe = i == len(controls)-1
                factors.append(mul(private(control, probe), bridge(spacer, int(probe))))
            physical[t, x] = trace_chain(factors)
            proposed[t, x] = sum(
                homogeneous(b, x) * fugacity**t.count(1-b)
                for b in (0, 1)) / (sum(z) * (1 + fugacity)**2)
    assert sum(proposed.values()) == 1
    partition = sum(physical.values())
    ratios = {w: Fraction(mass, partition)/proposed[w] for w, mass in physical.items()}
    moment = sum(proposed[w]*ratio**2 for w, ratio in ratios.items())
    bound = (1 + fugacity)**2 * rho**(2*coupling + 3)
    assert 1 < moment <= max(ratios.values()) <= bound
    return moment


def signed_cycle_model(signs, selectors, word, penalty):
    # One selector for each source pin and one for each of six binary clauses.
    # Every selector has a reward. Use a selector cycle with two copies per equality.
    edges = ((0, 1), (1, 2), (2, 0))
    cost = sum(x and not t for x, t in zip(word, selectors))
    cost += 2*sum(t != selectors[i-1] for i, t in enumerate(selectors))
    tables = []
    for edge_index, (left, right) in enumerate(edges):
        for forbidden_left in (0, 1):
            forbidden_right = forbidden_left ^ signs[edge_index] ^ 1
            first = word[left] != forbidden_left
            second = word[right] != forbidden_right
            t = selectors[3 + 2*edge_index + forbidden_left]
            tables.append(clause_private_weights(t, (first, second, second), penalty))
    tables.extend((Fraction(1), penalty**(1-t)) for t in selectors)
    return penalty**cost, tables


def integrated(model):
    fixed, tables = model
    return fixed * prod(sum(row) for row in tables)


def conditional_atom(tables, bits):
    return prod(row[bit]/sum(row) for row, bit in zip(tables, bits))


def check_signed_cycles(penalty):
    odds = 2*penalty/(1 + penalty**2)
    equalities = regeneration = 0
    for s01, s12 in words(2):
        signs = (s01, s12, s01 ^ s12)
        first_ground = (0, s01, s01 ^ s12)
        second_ground = tuple(1-x for x in first_ground)
        for b, reference in ((0, (0, 0, 0)), (1, first_ground), (1, second_ground)):
            homogeneous = (b,)*9
            previous = integrated(signed_cycle_model(signs, homogeneous, reference, penalty))
            for flips in words(3):
                word = tuple(x ^ d for x, d in zip(reference, flips))
                fixed, tables = signed_cycle_model(signs, homogeneous, word, penalty)
                current = integrated((fixed, tables))
                cut = sum(d != flips[i-1] for i, d in enumerate(flips))
                defect_ratio = odds**cut if b else penalty**sum(flips)
                assert current/previous == defect_ratio
                equalities += 1

                # On one mixed-sign cycle check the private-bit conditional
                # change at every singleton selector defect and two staggered masks.
                if signs != (1, 0, 1):
                    continue
                masks = [(0,)*9, (1,)*9, tuple(i % 2 for i in range(9)),
                         tuple(1 - i % 2 for i in range(9))]
                masks.extend(tuple(int(i == j) for i in range(9)) for j in range(9))
                for mask in masks:
                    changed = tuple(b ^ d for d in mask)
                    new_fixed, new_tables = signed_cycle_model(signs, changed, word, penalty)
                    new_mass = integrated((new_fixed, new_tables))
                    # Integrate each old conditional times its local likelihood ratio.
                    mean_ratio = new_fixed / fixed
                    for old, new in zip(tables, new_tables):
                        mean_ratio *= sum(old[i]/sum(old) * (new[i]/old[i]) for i in (0, 1))
                    assert mean_ratio == new_mass/current

                    for start in (0, 1):
                        bits = tuple((i + start) % 2 for i in range(len(tables)))
                        full_ratio = (new_fixed/fixed) * prod(
                            new[i]/old[i] for old, new, i in zip(tables, new_tables, bits))
                        importance = defect_ratio * conditional_atom(tables, bits) * full_ratio
                        refreshed = defect_ratio * mean_ratio * conditional_atom(new_tables, bits)
                        joint = new_fixed * prod(row[i] for row, i in zip(new_tables, bits))
                        assert importance == refreshed == joint/previous
                        regeneration += 1
    return equalities, regeneration


if __name__ == "__main__":
    penalty = Fraction(2, 13)
    print("Packet identities:", check_packets(penalty))
    print("Tautological padding identities:", check_padding(penalty))
    print("Shared-wire DAG word probabilities:", check_shared_dag(penalty))
    print("Tilted source second moment:", check_tilt(penalty))
    print("Two-selector physical second moment (rounded):", float(check_physical_lift()))
    print("Signed-cycle source ratios and private-bit regeneration:", check_signed_cycles(penalty))
