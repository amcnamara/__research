"""Sharp two-pulse head law and the coherent path budget on the native cycle."""

def path_amplification(initial_moduli, rotation_moduli):
    """Squared norm after each entrywise-absolute two-by-two anchor matrix."""
    a, b = initial_moduli
    for diagonal, cross in rotation_moduli:
        a, b = diagonal*a + cross*b, cross*a + diagonal*b
    return a*a + b*b


def parity_echo_probability(k, word, contrast):
    """Head mass after the common readout aligned to the two alternating words."""
    if k < 4 or k % 2 or not 0 <= word < 1 << k or not 0 <= contrast <= 1:
        raise ValueError("expected an even cycle, a head word, and contrast in [0,1]")
    sign = (-1) ** ((word.bit_count()+k//2) % 2)
    return (1 + sign*contrast) / (1 << k)


def completed_echo_cost(k, wall_odds, contrast):
    """Exact full moment after target conditional completion, at positive proposal mass."""
    if k < 4 or k % 2 or not 0 < wall_odds <= 1 or not 0 <= contrast < 1:
        raise ValueError("expected positive wall odds and contrast in [0,1)")
    norm = (1+wall_odds)**k + (1-wall_odds)**k
    base = (1+wall_odds**2)**k + (1-wall_odds**2)**k
    character = 2*(1-wall_odds**4)**(k//2)
    return (1 << k)*(base-contrast*character)/((1-contrast**2)*norm**2)
