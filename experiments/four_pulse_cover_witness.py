"""Four uniform native cost pulses for each routing interaction on a cover."""

from collections import defaultdict

from uniform_cost_witness_on_ordinary_covers import UniformCostCircuit, xor_labels


class FourPulseCircuit(UniformCostCircuit):
    def batches(self):
        # A source may control many distinct private paths in one tree level.
        yield from self.routing_batches()

    def window_instructions(self, turns, supports):
        selected = set(supports)
        magnitudes = {abs(self.terms[scope]) for scope in selected}
        if len(magnitudes) != 1:
            raise ValueError("a routing operation requires one coefficient magnitude")
        magnitude = magnitudes.pop()
        labels = {abs(x): 1 for row in self.base for x in row}
        sign_flips = set()
        for f, row in enumerate(self.base):
            previous = None
            path_label = 0
            for i, literal in enumerate(row):
                source = abs(literal)
                vertex = self.n + 2 + f * self.width + i * self.stride
                helper = vertex + 2
                path = (vertex,) if previous is None else (previous, vertex)
                source_path = (source, *path)
                storage = (source, helper)
                increment = 2
                if path in selected:
                    increment = 0
                    if self.terms[path] < 0:
                        sign_flips.add(vertex)
                elif source_path in selected:
                    increment = 1
                    if self.terms[source_path] < 0:
                        sign_flips.add(vertex)
                path_label ^= increment
                labels[vertex] = path_label
                labels[helper] = 1 if storage in selected else 2
                if storage in selected and self.terms[storage] < 0:
                    sign_flips.add(helper)
                previous = vertex

        # The printer can leave local fields at path vertices with label zero.
        # Cancel those fields after undoing the sign alignment.
        surviving = set()
        refund = defaultdict(list)
        for scope, coefficient in self.terms.items():
            if not scope or xor_labels(scope, labels):
                continue
            if sum(v in sign_flips for v in scope) % 2:
                coefficient = -coefficient
            if len(scope) == 1:
                refund[-turns * coefficient / magnitude].append(scope[0])
            elif scope in selected and coefficient == magnitude:
                surviving.add(scope)
            else:
                raise ValueError("the requested supports conflict in a private path")
        if surviving != selected:
            raise ValueError("the routing filter missed a requested interaction")

        physical_sign_flips = self.lift_sites(sign_flips)
        yield 'X', physical_sign_flips
        for g in range(4):
            pulses = self.lift_sites(v for v, tag in labels.items()
                                     if (g & tag).bit_count() % 2)
            yield 'X', pulses
            yield 'all_phase', turns / magnitude
            yield 'X', pulses
        yield 'X', physical_sign_flips
        for angle, sites in refund.items():
            yield 'exp_iZ', (angle, self.lift_sites(sites))
