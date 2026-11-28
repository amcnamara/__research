"""Replay an adaptive quantum emitter, its address cut, and its external validator."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import sqrt


def projector(a, b):
    norm = a*a + b*b
    return F(a*a, norm), F(a*b, norm), F(b*b, norm)


def trace_product(left, right):
    return left[0]*right[0] + 2*left[1]*right[1] + left[2]*right[2]


def add_scaled(table, key, scale, matrix):
    entry = table[key]
    for i in range(3):
        entry[i] += scale * matrix[i]


MIXED = (F(1, 2), F(0), F(1, 2))
VECTORS = ((1, 0), (3, 4), (5, 12), (8, 15))
STATES = [projector(*vector) for a, b in VECTORS for vector in ((a, b), (-b, a))]


def instrument(t, variant):
    """Each outcome measures a rank-one effect and prepares a named pure state."""
    weights = (2+t%2, 2, 1+(t+variant)%3, 2)
    outcomes = []
    for address, weight in enumerate(weights):
        basis = (address+t+variant) % len(VECTORS)
        for bit in range(2):
            effect = tuple(v*F(weight, sum(weights)) for v in STATES[2*basis+bit])
            new = (2*address + bit + t + variant) % len(STATES)
            label = None if address == 3 else (address, bit)
            outcomes.append((label, effect, new))
    assert tuple(map(sum, zip(*(row[1] for row in outcomes)))) == (1, 0, 1)
    return outcomes


def records(steps, start):
    """Enumerate every quantum outcome path, including hidden idle outcomes."""
    if not steps:
        yield (), start, F(1)
        return
    for label, effect, new in steps[0]:
        probability = trace_product(start, effect)
        if probability:
            for labels, state, mass in records(steps[1:], STATES[new]):
                yield (label,) + labels, state, probability*mass


def occupied(labels):
    emitted = [label for label in labels if label is not None]
    values = dict(emitted)
    return values if len(values) == len(emitted) else None


def report(values, is_prefix):
    if values is None:
        return None
    mask = frozenset(values) if is_prefix else frozenset(range(3)).difference(values)
    singles = mask.intersection((0, 1))
    if len(singles) != 1:
        return None
    i = next(iter(singles))
    # Positions 0,1,2 are u,v,u XOR v. Choose the common old bit on the
    # opposite side from its pair column.
    if is_prefix:
        bit = values[i] ^ values.get(2, 0)
    else:
        bit = values[1-i] ^ values.get(2, 0)
    return mask, bit


def suffix_effects(steps):
    effects = defaultdict(lambda: [F(0)]*3)
    if not steps:
        return effects
    for label, effect, new in steps[0]:
        for labels, _, mass in records(steps[1:], STATES[new]):
            key = report(occupied((label,) + labels), False)
            if key is not None:
                add_scaled(effects, key, mass, effect)
    return effects


def first_stop(labels):
    return next((t for t, label in enumerate(labels, 1)
                 if label is not None and label[0] in (0, 1)), None)


def verify_quantum(variant):
    steps = [instrument(t, variant) for t in range(4)]
    diagonal, selected, accepted = Counter(), Counter(), Counter()
    total, collisions, legal, rejected = F(0), F(0), 0, 0
    for labels, _, mass in records(steps, MIXED):
        total += mass
        values = occupied(labels)
        if values is None:
            collisions += mass
            continue
        if len(values) != 3:
            continue
        legal += 1
        t = first_stop(labels)
        left = report(occupied(labels[:t]), True)
        right = report(occupied(labels[t:]), False)
        if left == right:
            diagonal[t, left] += mass
        # A verifier using both sides. Some orders are rejected in full.
        first = next(label for label in labels if label is not None)
        keep = F((first[0] + values[0] + values[2] + t + variant) % 4, 3)
        word = values[0], values[1], values[2]
        accepted[word] += keep*mass
        if not keep:
            rejected += 1
        if left == right:
            selected[t, left] += keep*mass
    assert total == 1 and 0 < collisions < 1 and rejected > 0

    predicted, stops = Counter(), []
    for t in range(1, len(steps)+1):
        prefix = defaultdict(lambda: [F(0)]*3)
        for labels, state, mass in records(steps[:t], MIXED):
            if first_stop(labels) != t:
                continue
            key = report(occupied(labels), True)
            if key is not None:
                add_scaled(prefix, key, mass, state)
        effects = suffix_effects(steps[t:])
        a, c, d = (tuple(map(sum, zip(*effects.values()))) if effects else (0, 0, 0))
        assert a <= 1 and d <= 1 and (1-a)*(1-d) >= c*c
        stops.append(sum(rho[0]+rho[2] for rho in prefix.values()))
        for key in prefix.keys() & effects.keys():
            mass = trace_product(prefix[key], effects[key])
            assert mass <= (prefix[key][0]+prefix[key][2]) * (effects[key][0]+effects[key][2])
            predicted[t, key] += mass
    assert all(p > 0 for p in stops) and sum(stops) <= 1
    assert predicted == diagonal
    assert all(mass <= predicted[key] for key, mass in selected.items())
    alpha = sum(accepted.values())
    targets = [(u, v, u ^ v) for u, v in product(range(2), repeat=2)]
    affinity = sum(sqrt(accepted[z]/alpha/4) for z in targets)
    actual_moment = sum(alpha/(16*accepted[z]) for z in targets)
    subbound = sum(sqrt(mass/2) for mass in selected.values())
    assert affinity*sqrt(alpha) <= subbound + 1e-13
    assert subbound <= sum(sqrt(p) for p in stops) + 1e-13  # b S = 1
    assert actual_moment >= alpha/4 and actual_moment * affinity**2 >= 1-1e-13
    return legal, len(diagonal), rejected


def feedback_paths():
    honest, guessed = Counter(), Counter()
    records_tested = 0
    for u, v, route in product(range(2), repeat=3):
        first = route
        for guesses in (None, *product(range(2), repeat=2)):
            labels = [(first, (u, v)[first])]
            answers = []

            def query(address):
                value = int(address in dict(labels))
                answer = value if guesses is None else guesses[len(answers)]
                answers.append((answer, value))
                return answer

            next_address = query(0)
            if not next_address:
                next_address = 2 if query(1) else 1
            labels.append((next_address, (u, v, u ^ v)[next_address]))
            for i in range(3):
                if i not in (first, next_address):
                    labels.append((i, (u, v, u ^ v)[i]))
            keep = F(1+(u ^ route), 2)
            if len(labels) != 3 or any(a != b for a, b in answers):
                continue
            if guesses is None:
                honest[tuple(labels)] += keep/8
            else:
                guessed[tuple(labels)] += keep/(32*2**(2-len(answers)))
                records_tested += 1
    assert honest and all(guessed[key] == mass/4 for key, mass in honest.items())
    assert guessed.keys() == honest.keys()
    return records_tested


if __name__ == "__main__":
    results = [verify_quantum(i) for i in range(4)]
    print("legal paths, diagonal reports, fully rejected paths:", *map(sum, zip(*results)))
    print("variable-length correct feedback records:", feedback_paths())
