"""Exact uniform component words with a bounded-time private sampler and one rare common label."""

from dataclasses import dataclass

from high_girth_tables_for_balanced_pivot_sources import optimal_word
from small_components_of_the_balanced_exterior import ExteriorComponents


@dataclass(frozen=True)
class RareWordLaw:
    maximum_bits: int
    component_count: int

    def __post_init__(self):
        if self.maximum_bits < 1 or self.component_count < 1:
            raise ValueError("a positive component count and word length are required")

    @property
    def private_bits(self):
        return 2*self.maximum_bits + (2*self.component_count-1).bit_length()

    def masses(self, bits):
        """Numerators per nonreference word on the common and rare branches."""
        if not 0 <= bits <= self.maximum_bits:
            raise ValueError("a component word exceeds the shared alphabet")
        denominator = 1 << self.maximum_bits
        local = 1 << bits
        total = 1 << self.private_bits
        target = total*denominator//local
        common, rare = divmod(target, denominator-1)
        return common, rare, total

    def value(self, bits, reference, flag, ticket):
        common, rare, total = self.masses(bits)
        local = 1 << bits
        if flag not in (0, 1) or not 0 <= ticket < total or not 0 <= reference < local:
            raise ValueError("invalid label, private ticket or reference")
        width = rare if flag else common
        offset = 1 + ticket//width if ticket < (local-1)*width else 0
        return reference ^ offset


def draw_exterior(model, reference, flag, rng):
    if any(v not in reference or reference[v] not in (0, 1)
           for sites in model.sites.values() for v in sites):
        raise ValueError("the reference must give each named exterior bit")
    law = RareWordLaw(max(map(len, model.sites.values())), len(model.sites))
    output = {}
    for sites in model.sites.values():
        old = sum(reference[v] << i for i, v in enumerate(sites))
        value = law.value(len(sites), old, flag, rng.getrandbits(law.private_bits))
        output.update((v, value >> i & 1) for i, v in enumerate(sites))
    return output


def shared_flag_word(rows, reference, rng):
    model = ExteriorComponents(rows)
    maximum = max(map(len, model.sites.values()))
    flag = int(rng.getrandbits(maximum) == 0)
    exterior = draw_exterior(model, reference, flag, rng)
    return optimal_word(model.rows, exterior), flag
