"""Exact primal and dual certificates for variable sign reads on the six-edge theta graph."""

from collections import Counter
from fractions import Fraction


ARMS = (3, 12, 48)
WORDS = range(64)
DIFFERENCES = tuple(y for y in WORDS if len({(y & a).bit_count() % 2 for a in ARMS}) == 1)


def state_key(mask, answers):
    # C and D are the two parities on a fully read arm. A gauge can flip all
    # three arm parities at once. A partial arm has no gauge-invariant parity.
    letters = []
    for arm in ARMS:
        count = (mask & arm).bit_count()
        letters.append("AB"[count] if count < 2 else "CD"[(answers & arm & mask).bit_count() % 2])
    return min("".join(sorted(letters)), "".join(sorted("D" if x == "C" else "C" if x == "D" else x
                                                        for x in letters)))


def query_key(mask, answers, i):
    return "Q" + state_key(mask, answers) + str((mask & ARMS[i // 2]).bit_count())


def stop_key(mask, errors):
    labels = ("A", "BC", "DEF")
    letters = [labels[(mask & arm).bit_count()][(mask & arm & errors).bit_count()] for arm in ARMS]
    return "S" + "".join(sorted(letters))


def target(hidden, y):
    weights = sum(3 ** (6 - (hidden ^ z).bit_count()) for z in DIFFERENCES)
    return Fraction(3 ** (6 - (hidden ^ y).bit_count()), weights)


def constraints():
    equalities, costs = {}, {}
    for mask in WORDS:
        for answers in WORDS:
            if answers & ~mask:
                continue
            row = Counter(stop_key(mask, answers ^ y) for y in DIFFERENCES)
            for i in range(6):
                bit = 1 << i
                if mask & bit:
                    row[query_key(mask ^ bit, answers, i)] -= 1
                else:
                    row[query_key(mask, answers, i)] += 1
            key = "F" + state_key(mask, answers)
            entry = (row, Fraction(mask == 0))
            if key in equalities:
                assert equalities[key] == entry
            equalities[key] = entry
    for h in WORDS:
        atom = "P" + "".join(str(x) for x in sorted((h & arm).bit_count() for arm in ARMS))
        entry = (Counter(stop_key(mask, h) for mask in WORDS), target(h, 0))
        if atom in equalities:
            assert equalities[atom] == entry
        equalities[atom] = entry
        row = Counter(query_key(mask, h, i) for mask in WORDS for i in range(6) if not mask & (1 << i))
        row["Z"] = -1
        key = "C0" if h in DIFFERENCES else "C1"
        if key in costs:
            assert costs[key] == row
        costs[key] = row
    return equalities, costs


# Unconditional realization masses per concrete action, in units of 1/18240.
WEIGHTS = Counter({
    "QAAA0": 3000, "QAAB0": 176, "QAAB1": 1960, "QAAC0": 944,
    "QABB0": 32, "QABC0": 304, "QBBC1": 40, "QBCD1": 160,
    "SAAA": 15, "SAAB": 42, "SAAD": 36, "SABB": 72, "SABD": 168,
    "SBBB": 48, "SBBD": 528, "SBDD": 160, "SDDE": 272, "SDEF": 24,
})

ROW_ORDER = (
    "FAAA FAAB FAAC FABB FABC FACC FACD FBBB FBBC FBCC FBCD FCCC FCCD "
    "P000 P001 P002 P011 P012 P022 P111 P112 P122 P222"
).split()
DUAL_ZERO = (3, 12, 3, 12, 0, -1, -2, 0, -12, -8, -4, -2, -1, 1, 2, -3, -8, 4, -9, 0, -32, 2, -5)
DUAL_NONZERO_TIMES_THREE = (9, 36, 9, 36, 0, -7, -2, 0, -36, -20, -16, -2, -7,
                            1, 14, -15, -32, 28, -33, 0, -104, 14, -17)


def actions(mask, answers):
    for i in range(6):
        if not mask & (1 << i):
            weight = WEIGHTS[query_key(mask, answers, i)]
            if weight:
                yield True, i, weight
    for y in DIFFERENCES:
        weight = WEIGHTS[stop_key(mask, answers ^ y)]
        if weight:
            yield False, y, weight


def lift(y, root):
    endpoint = root ^ ((y & 3).bit_count() % 2)
    middle = sum((root ^ ((y >> (2 * arm)) & 1)) << (2 + arm) for arm in range(3))
    return root + 2 * endpoint + middle


def draw(read_sign, randrange):
    """Sample a five-spin word. read_sign(i) is the only access to the six input bits."""
    mask = answers = 0
    while True:
        choices = list(actions(mask, answers))
        ticket = randrange(sum(w for _, _, w in choices))
        for query, value, w in choices:
            if ticket < w:
                break
            ticket -= w
        if not query:
            return lift(value, randrange(2))
        mask |= 1 << value
        answers |= read_sign(value) << value


def forward(hidden):
    # Sum the actual conditional action probabilities in the executable sampler.
    reaching = Counter({0: Fraction(1)})
    outputs = Counter()
    reads = 0
    for mask in WORDS:  # every child adds a bit and has a larger mask
        if not reaching[mask]:
            continue
        choices = list(actions(mask, hidden & mask))
        total = sum(w for _, _, w in choices)
        assert total > 0
        for query, value, w in choices:
            weight = reaching[mask] * w / total
            if query:
                reaching[mask | (1 << value)] += weight
                reads += weight
            else:
                for root in (0, 1):
                    outputs[lift(value, root)] += weight / 2
    assert sum(outputs.values()) == 1 and len(outputs) == 32
    for y in DIFFERENCES:
        for root in (0, 1):
            assert outputs[lift(y, root)] == target(hidden, y) / 2
    assert reads == (Fraction(283, 95) if hidden in DIFFERENCES else Fraction(859, 285))


def check_certificates():
    rows, costs = constraints()
    assert sorted(rows) == ROW_ORDER
    variables = set().union(*(row.keys() for row, _ in rows.values()))
    assert set(WEIGHTS) <= variables
    for row, rhs in rows.values():
        assert sum(row[x] * WEIGHTS[x] for x in variables) == rhs * 18240
    total = 0
    for key, numerators, denom, optimal in (("C0", DUAL_ZERO, 1, Fraction(283, 95)),
                                            ("C1", DUAL_NONZERO_TIMES_THREE, 3, Fraction(859, 285))):
        dual = dict(zip(ROW_ORDER, (Fraction(v, denom) for v in numerators)))
        assert sum(dual[name] * rhs for name, (_, rhs) in rows.items()) == optimal
        assert sum(costs[key][x] * WEIGHTS[x] for x in variables) == optimal * 18240
        for x in variables:
            price = sum(dual[name] * row[x] for name, (row, _) in rows.items())
            assert price <= costs[key][x]
            assert not WEIGHTS[x] or price == costs[key][x]
            total += 1
    return len(rows), total


if __name__ == "__main__":
    rows, inequalities = check_certificates()
    for h in WORDS:
        forward(h)
    print(f"Verified {rows} rational primal rows, {inequalities} dual inequalities and 2048 full spin probabilities.")
    print("Expected reads  zero syndrome 283/95, nonzero 859/285, uniform prior 571/190.")
