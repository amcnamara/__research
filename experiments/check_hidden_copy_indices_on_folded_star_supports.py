"""Undo index injection after independent name changes, sign gauges and bank exchanges."""

from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from removing_copy_indices_from_complete_signed_stars import projected_signature, remove_indices


def actual_banks():
    bits = {1+sum(b << p for b, p in zip(values, (1, 2, 4, 6)))
            for values in product(range(2), repeat=4)}
    banks = defaultdict(Counter)
    for _, v, side, a, b, phase, weight in actual_atoms():
        if a in bits and b in bits:
            for rev in (0, 1):
                pair = tuple(sorted(((-1)**rev*a, (-1)**(rev ^ phase)*b)))
                banks[v, side][pair] += weight
    return [(banks[v, 0], banks[v, 1]) for v in range(3)]


def connected_banks():
    # Three exterior scopes. A different original left question joins each neighboring pair.
    out = []
    for i in range(3):
        arms = [Counter(), Counter()]
        for k in (i, (i+1) % 3):
            x, y, z = range(3*k+1, 3*k+4)
            for j, (a, b) in enumerate(((x, y), (y, z), (z, x))):
                arms[0][a, -b] = 1+j
                arms[1][-a, b] = 4-j
        out.append(arms)
    return out


def test(banks, k):
    raw = sorted({abs(v) for arms in banks for bank in arms for pair in bank for v in pair})
    rng = Random(712843+k)
    names = list(range(1, len(raw)*k+1))
    rng.shuffle(names)
    hidden = {key: (-1)**rng.randrange(2)*v for key, v in zip(product(raw, range(k)), names)}
    weights = Counter()
    truth = Counter()
    tapes = list(permutations(range(k), 4))
    for left, right in banks:
        for a, wa in left.items():
            for b, wb in right.items():
                old = tuple(sorted(((tuple(sorted(a)),), (tuple(sorted(b)),))))
                truth[old] += wa*wb*len(tapes)
                for indices in tapes:
                    endpoints = [hidden[abs(v), j]*(-1 if v < 0 else 1) for v, j in zip(a+b, indices)]
                    arm = tuple(sorted(((tuple(sorted(endpoints[:2])),), (tuple(sorted(endpoints[2:])),))))
                    weights[arm] += wa*wb
    quotient = remove_indices(weights, omit_connectors=False)
    classes = {}
    index = {}
    for (x, i), g in hidden.items():
        v = abs(g)
        assert index.setdefault(i, quotient.index[v]) == quotient.index[v]
        value = quotient.signed_name[v] * (-1 if g < 0 else 1)
        assert classes.setdefault(x, value) == value
    assert len(set(index.values())) == k and len({abs(v) for v in classes.values()}) == len(raw)
    expected = Counter()
    for star, weight in truth.items():
        expected[projected_signature(star, classes)] += weight
    assert quotient.weights == expected
    return len(raw), k, len(weights), len(quotient.weights)


if __name__ == "__main__":
    print("Genuine masked right records with full four-index injection", test(actual_banks(), 4))
    print("Three connected scopes and a common hidden index permutation", test(connected_banks(), 5))
