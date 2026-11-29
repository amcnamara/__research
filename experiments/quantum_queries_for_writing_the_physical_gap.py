"""Exact pair-query parity reduction and bounded-fan-in modular aggregation."""


def _input(word, budget, fan_in):
    values = tuple(word)
    if not values or any(value not in (0, 1) for value in values):
        raise ValueError("a nonempty Boolean word is required")
    if type(budget) is not int or budget < 1 or type(fan_in) is not int or fan_in < 2:
        raise ValueError("the local budget must be positive and fan-in at least two")
    return values


def _combine(layer, modulus, fan_in):
    rounds = 0
    while len(layer) > 1:
        layer = [sum(layer[start:start + fan_in]) % modulus
                 for start in range(0, len(layer), fan_in)]
        rounds += 1
    return layer[0], rounds


def parallel_parity(word, budget, fan_in=2):
    """Simulate the exact pair-query leaves and their classical combining gates."""
    values = _input(word, budget, fan_in)
    leaves = []
    for start in range(0, len(values), 2 * budget):
        parity = 0
        end = min(start + 2 * budget, len(values))
        for i in range(start, end, 2):
            left = (-1) ** values[i]
            right = (-1) ** values[i + 1] if i + 1 < end else 1
            # After the phase query, the symmetric/antisymmetric measurement is exact.
            symmetric, antisymmetric = left + right, left - right
            assert symmetric * antisymmetric == 0
            parity ^= int(antisymmetric != 0)
        leaves.append(parity)
    return _combine(leaves, 2, fan_in)


def parallel_residue(word, coefficients, modulus, budget, fan_in=2):
    """Each leaf reads at most budget raw bits and sends one partial residue."""
    values = _input(word, budget, fan_in)
    if type(modulus) is not int or modulus < 2:
        raise ValueError("the modulus must be at least two")
    terms = [a * b for a, b in zip(values, coefficients, strict=True)]
    leaves = [sum(terms[i:i + budget]) % modulus for i in range(0, len(values), budget)]
    return _combine(leaves, modulus, fan_in)
