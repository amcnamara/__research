"""Sequential noisy parity observations on the original exterior names at one physical weight."""

from fractions import Fraction as F

from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, ERROR, coin_draw, lower_interval_coin
from synthesizing_pauli_clause_updates import parity


def reference_scopes(names, reference):
    """Use the same odd reference on every single-site measurement outside its 59 names."""
    if reference < 0 or reference.bit_count() != 59 or reference.bit_length() > names:
        raise ValueError("the common reference must consist of 59 of the supplied exterior names")
    sites = [i for i in range(names) if not reference >> i & 1]
    return sites, [reference | (1 << i) for i in sites]


def observe_scopes(scopes, gauge, reader, rng, *, copies=24, error=ERROR):
    """Return canonical observations. The reader sees physical labels on completed prefixes."""
    if copies < 1 or not 0 <= error < F(1,2):
        raise ValueError("positive copy count and probability error below one half are required")
    theta = COLD**copies/(1+COLD**copies)
    history, canonical = [], []
    for scope in scopes:
        physical = F(reader(history,scope,copies))
        gauge_bit = parity(scope & gauge)
        reported = 1-physical if gauge_bit else physical
        noisy = theta + (1-2*theta)*reported
        chance = lower_interval_coin(noisy,(1-2*theta)*error)
        label = coin_draw(chance,rng)
        canonical.append(label)
        history.append((scope,label ^ gauge_bit))
    return canonical


def referenced_word(sites, labels):
    return sum(bit << i for i,bit in zip(sites,labels,strict=True))
