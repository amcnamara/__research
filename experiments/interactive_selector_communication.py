"""Check likelihood witnesses, variable-length feedback and rare target transfers."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import e, log2

from physical_selector_born_cuts import physical_cuts


def entropy(weights):
    return -sum(float(w) * log2(w) for w in weights if w)


def marginals(joint):
    left, right = Counter(), Counter()
    for (a, b), weight in joint.items():
        left[a] += weight
        right[b] += weight
    return left, right


def mutual_information(joint):
    left, right = marginals(joint)
    return entropy(left.values()) + entropy(right.values()) - entropy(joint.values())


def likelihood_checks():
    cases = positive = 0
    for dim in (8, 32, 64, 128):
        uniform = Fraction(1, dim)
        for tilt in (1, 3, 9):
            left = [1 + tilt * (i % 3) for i in range(dim)]
            right = [1 + tilt * (i % 5) for i in range(dim)]
            norm = sum(left) * sum(right)
            for exact in (Fraction(1, 8), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
                q = {(a, b): exact * uniform * (a == b) + (1 - exact) * Fraction(left[a] * right[b], norm)
                     for a, b in product(range(dim), repeat=2)}
                qa, qb = marginals(q)
                info = mutual_information(q)
                cost = sum(uniform ** 2 / q[i, i] for i in range(dim))
                for epsilon in (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
                    event = [i for i in range(dim) if qa[i] * qb[i] * epsilon ** 2 <= uniform ** 2]
                    target_mass = len(event) * uniform
                    ref_mass = sum(qa[i] * qb[i] for i in event)
                    proposal_mass = sum(q[i, i] for i in event)
                    assert target_mass >= 1 - epsilon and ref_mass <= uniform / epsilon ** 2
                    assert cost * proposal_mass >= target_mass ** 2
                    q0 = (1 - epsilon) ** 2 / cost
                    lower = float(q0) * max(0, log2(dim * epsilon ** 2 * q0 / e))
                    assert info + 1e-12 >= lower
                    positive += lower > 0
                    cases += 1
    assert positive
    return cases, positive


def measured_pair(a, b, left_basis, right_basis):
    c, s = left_basis
    f, h = right_basis
    left, right = ((c, s), (-s, c)), ((f, h), (-h, f))
    norm = a ** 2 + b ** 2
    joint = {(i, j): (a * left[i][0] * right[j][0] + b * left[i][1] * right[j][1]) ** 2 / norm
             for i, j in product(range(2), repeat=2)}
    assert sum(joint.values()) == 1
    return joint


def feedback_checks():
    cases = 0
    bases = [(Fraction(1), Fraction(0)), (Fraction(3, 5), Fraction(4, 5)),
             (Fraction(5, 13), Fraction(12, 13))]
    for a in (Fraction(1, 2), Fraction(2, 3), Fraction(3, 4)):
        # Alice's first public outcome heralds a Bell pair, or a product state.
        p = a ** 2 / (1 + a ** 2)
        initial = entropy((p, 1 - p))
        success = 2 * p
        assert success > 0 and initial < 1
        for r, rc in bases[1:]:
            for s, sc in reversed(bases[1:]):
                leaves = {"0": (1 - success, Fraction(1), Fraction(0))}
                for name, x, y in (("10", r, s), ("11", rc, -sc)):
                    leaves[name] = (success * (x ** 2 + y ** 2) / 2, x, y)
                assert sum(w for w, _, _ in leaves.values()) == 1
                length = sum(len(label) * row[0] for label, row in leaves.items())
                transcript = entropy(row[0] for row in leaves.values())
                assert transcript <= float(length) + 1e-12
                for i, j in product(range(len(bases)), repeat=2):
                    tagged, hidden = Counter(), Counter()
                    conditional_info = conditional_ent = 0
                    for index, (label, (w, x, y)) in enumerate(leaves.items()):
                        # The second public bit reaches Alice before her final measurement.
                        lm = bases[(i + index) % 3]
                        rm = bases[(j + 2 * index) % 3]
                        law = measured_pair(x, y, lm, rm)
                        branch_ent = entropy(v ** 2 / (x ** 2 + y ** 2) for v in (x, y))
                        branch_info = mutual_information(law)
                        assert branch_info <= branch_ent + 1e-12
                        conditional_info += float(w) * branch_info
                        conditional_ent += float(w) * branch_ent
                        for (lbit, rbit), value in law.items():
                            tagged[(label, lbit), (label, rbit)] += w * value
                            hidden[lbit, rbit] += w * value
                    revealed = mutual_information(tagged)
                    assert abs(revealed - (transcript + conditional_info)) < 1e-12
                    assert mutual_information(hidden) <= revealed + 1e-12
                    assert conditional_ent <= initial + 1e-12
                    assert revealed <= initial + float(length) + 1e-12
                    cases += 1
    return cases


def rare_transfers():
    raw, _, _, _ = physical_cuts()
    # Each party holds one source bit and two of the four selectors.
    target = {(x, a, b, y, c, d): p for (x, y, a, b, c, d), p in raw.items()}
    cases = 0
    for budget in (1, 4, 16, 64):
        rare = Fraction(1, budget)
        for default in target:
            out = Counter({default: 1 - rare})
            expected = 1 - rare  # transcript 0 on the default branch
            transcripts = {"0"}
            for word, p in target.items():
                # Three symbols per party in this miniature physical record.
                message = "1" + "".join(str(bit) for bit in word[3:])
                transcripts.add(message)
                received = tuple(int(bit) for bit in message[1:])
                out[word[:3] + received] += rare * p
                expected += rare * p * len(message)
            assert sum(2 ** -len(transcript) for transcript in transcripts) == 1
            assert expected == 1 + 3 * rare and sum(out.values()) == 1
            assert sum(p ** 2 / out[word] for word, p in target.items()) <= budget
            cases += 1
    return cases


if __name__ == "__main__":
    cases, positive = likelihood_checks()
    print(f"Checked {cases} likelihood witnesses, including {positive} positive information lower bounds.")
    print(f"Checked {feedback_checks()} heralded two-way quantum protocols with three possible transcripts each.")
    print(f"Verified {rare_transfers()} prefix-coded transfers on a miniature physical ring.")
