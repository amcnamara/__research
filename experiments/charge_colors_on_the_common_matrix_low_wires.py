"""Read third-address pins from the two low operands on anonymous common-matrix prints."""

from collections import defaultdict
from functools import cache
from math import isqrt

from ordered_old_formula_from_reference_charts import numbered_reference
from recover_old_clauses_from_robust_reprints import decode_scopes, recover_parity_scopes
from third_shore_marks_on_the_common_matrix import clause_programs, price_pinned_source
from word_maps_for_anonymous_robust_reprints import actual_hubs


def signatures(graph, colors):
    for v, neighbors in enumerate(graph):
        yield (colors[v], *sorted(colors[w] for w in neighbors))


class LowWireTemplate:
    """Six rounds with the same finite color dictionary on the template and received wire."""

    def __init__(self, side):
        if side < 2 or side % 2:
            raise ValueError("the low wire requires four equal quarters")
        self.size = side**2
        grid = numbered_reference(side)
        graph = [grid[i] for i in range(self.size)]
        quarters = [4*i//self.size for i in range(self.size)]
        colors = [int(b in (1, 2)) for b in quarters]
        self.palettes = []
        self.known_quarters = []
        self.trace = []
        for depth in range(7):
            masks = defaultdict(int)
            for color, quarter in zip(colors, quarters):
                masks[color] |= 1 << quarter
            mixed = {c for c, mask in masks.items() if mask.bit_count() > 1}
            self.trace.append((len(masks), len(mixed), sum(c in mixed for c in colors)))
            self.known_quarters.append({c:mask.bit_length()-1 for c, mask in masks.items()
                                        if c not in mixed})
            if not mixed:
                break
            if depth == 6:
                raise ValueError("six rounds do not identify the quarters of this template")
            palette = {}
            colors = [palette.setdefault(key, len(palette)) for key in signatures(graph, colors)]
            self.palettes.append(palette)

    def read(self, graph, charges, rounds=None):
        if len(charges) != self.size or len(graph) != self.size:
            raise ValueError("wrong number of occupied low-wire hubs")
        steps = len(self.palettes) if rounds is None else min(rounds, len(self.palettes))
        if steps < 0:
            raise ValueError("negative refinement depth")
        colors = charges
        try:
            for palette in self.palettes[:steps]:
                colors = [palette[key] for key in signatures(graph, colors)]
        except KeyError as exc:
            raise ValueError("the received low wire has an unrecognized charge color") from exc
        return [self.known_quarters[steps].get(c) for c in colors]


@cache
def low_template(side):
    return LowWireTemplate(side)


def low_wire_pins(geometry):
    gate_clause, thirds = clause_programs(geometry)
    low = {abs(x) for c in geometry.final_clauses.values() for x in c} - thirds
    near = geometry.clean_neighbors
    wires = defaultdict(list)
    for pairs in actual_hubs(near):
        wire = geometry.wire_at[pairs[0][0]]
        if wire in low:
            wires[wire].append(pairs)
    if wires.keys() != low:
        raise ValueError("an old low operand has no recovered hubs")
    pins = {}
    for hubs in wires.values():
        graph = [set() for _ in hubs]
        seams = defaultdict(list)
        charges, third_at = [], []
        for i, pairs in enumerate(hubs):
            attached = [a for a, _ in pairs if len(near[a]) == 64]
            if len(attached) != 1:
                raise ValueError("a low hub needs one attached gate")
            gate = geometry.gate_at[geometry.module_at[attached[0]]]
            clause = geometry.final_clauses[gate_clause[gate]]
            (third,) = [abs(x) for x in clause if abs(x) in thirds]
            third_at.append(third)
            charges.append(sum(x > 0 for x in clause) % 2)
            for a, _ in pairs:
                if len(near[a]) == 96:
                    seams[a].append(i)
        for ends in seams.values():
            if len(ends) != 2 or ends[0] == ends[1]:
                raise ValueError("a low-wire seam needs two distinct hubs")
            i, j = ends
            graph[i].add(j)
            graph[j].add(i)
        quarters = low_template(isqrt(len(hubs))).read(graph, charges, rounds=4)
        for third, quarter in zip(third_at, quarters):
            if quarter is None:
                continue
            v = quarter % 2
            if pins.setdefault(third, v) != v:
                raise ValueError("two low occurrences disagree on the associated third address")
    if pins.keys() != thirds:
        raise ValueError("a third operand received no low-wire vote")
    return pins


def received_low_readout(printed_clauses):
    source, geometry = decode_scopes(*recover_parity_scopes(printed_clauses), retain_geometry=True)
    return price_pinned_source(source, low_wire_pins(geometry))
