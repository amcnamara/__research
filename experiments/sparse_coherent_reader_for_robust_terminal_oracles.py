"""Deterministic sparse simulation for a routing oracle and a final data read.

A layer's real matrix entries have integer numerators over one square root.
Column callbacks receive the ordinary routing-bit reader. Native basis states
and final addresses are nonnegative integers. Private bits can be retained.
"""

from collections import defaultdict
from dataclasses import dataclass
from math import isqrt
from typing import Callable, Iterable, Sequence


ReadBit = Callable[[int], int]
Column = Callable[[int, ReadBit], Iterable[tuple[int, int]]]


@dataclass(frozen=True)
class Layer:
    denominator_squared: int
    column: Column


@dataclass(frozen=True)
class Readout:
    bit: int
    method: str
    addresses: tuple[int, ...]
    routing_reads: int
    column_calls: int
    peak_states: int
    clipped_coordinates: int
    retained_numerators: dict[int, int]
    denominator: int


def terminal_read(
    layers: Sequence[Layer],
    address_of: Callable[[int], int],
    read_route: ReadBit,
    read_data: ReadBit,
    cut_bound: int,
    initial: int = 0,
) -> Readout:
    """Return a decision with ordinary table calls. The cut bound is a promise.

    A basis column represents a unitary matrix column and lists its nonzero
    entries. No predecessor lists or important terminal addresses are inputs.
    """
    if cut_bound < 1:
        raise ValueError("the cut bound must be positive")
    root = isqrt(cut_bound - 1) + 1
    scale_squared = (64 * max(1, len(layers)) * root) ** 2
    denominator = 1
    amplitudes = {initial: 1}
    routing_bits = {}
    column_calls = clipped = 0
    peak = 1

    def route(site: int) -> int:
        if site not in routing_bits:
            routing_bits[site] = read_route(site)
        return routing_bits[site]

    for layer in layers:
        if layer.denominator_squared < 1:
            raise ValueError("a layer needs a positive squared denominator")
        advanced = defaultdict(int)
        column_calls += len(amplitudes)
        for state, amplitude in amplitudes.items():
            for target, coefficient in layer.column(state, route):
                advanced[target] += amplitude * coefficient
        denominator *= layer.denominator_squared
        amplitudes = {}
        for state, value in advanced.items():
            if value * value * scale_squared >= denominator:
                amplitudes[state] = value
            elif value:
                clipped += 1
        peak = max(peak, len(amplitudes))

    masses = defaultdict(int)
    for state, numerator in amplitudes.items():
        masses[address_of(state)] += numerator * numerator
    if sum(masses.values()) > denominator:
        raise ValueError("the supplied columns increased the norm above one")
    heavy = tuple(y for y, mass in masses.items() if 2 * mass > denominator)
    if heavy:
        addresses, method = heavy, "one"
    else:
        addresses = tuple(sorted(y for y, mass in masses.items()
                                 if 4 * mass > denominator))
        method = "three" if len(addresses) == 3 else "default"
    if method == "default":
        bit, addresses = 0, ()
    else:
        bit = int(2 * sum(read_data(y) for y in addresses) > len(addresses))
    return Readout(bit, method, addresses, len(routing_bits), column_calls, peak,
                   clipped, dict(masses), denominator)
