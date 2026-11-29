"""Compile the success test and fair fallback onto original alternating-cycle slots."""

from broadcasting_marker_orientations_on_the_native_cycle import MarkerBroadcastCycle
from counting_marked_sites_with_the_native_anchor import NativeAnchorCount
from native_marker_broadcast_gates import NativeTokenCompiler
from scored_marker_broadcast import CertifiedToken


class ScoredTokenCompiler(NativeTokenCompiler):
    def __init__(self, k, spacing, decorated=False, *, elect=False):
        # Reuse native path addressing, bus gates and local routing. The checked
        # circuit packs its work wires around the actual pinned ports below.
        super().__init__(MarkerBroadcastCycle(k, spacing), decorated)
        self.program = CertifiedToken(k, spacing, elect=elect)
        digit_slots = tuple(range(4, 5+self.program.bits))
        self.count_bus = NativeAnchorCount(k, decorated, flag_slot=3, digit_slots=digit_slots)
        count_data = self.count_bus.banks[3][0]
        self.digit_names = self.program.bank("global_count", len(digit_slots))
        digits = [self.count_bus.banks[s][0] for s in digit_slots]
        reserved = {
            self.shift_leaf, abs(self.blocks[0][6+2*decorated][1]),
            self.donor, self.receiver,
            abs(self.blocks[1][-3][2]), abs(self.blocks[2][-3][2]),
            count_data, *digits,
        }
        available = sorted(self.block.keys() - reserved)
        if len(available) < len(self.program.names):
            raise AssertionError("insufficient private wires for the counted native circuit")
        self.reg = dict(zip(self.program.names, available))
        self.reg.update(zip(self.digit_names, digits))
        self.count_data = count_data

    def _count(self, source, relation, bound, dest):
        count_gates = tuple(self.count_bus.gates())
        yield from self.cx(self.reg[source], self.count_data)
        yield from self._count_layers(count_gates, inverse=False)
        exact = self.program.equals(self.digit_names, bound)
        yield from self._local_flag(exact, dest)
        if relation == "le":
            # Equality or the unique highest differing bit with count < bound.
            for j, (_, bit) in enumerate(exact):
                if bit:
                    yield from self._local_flag([(self.digit_names[j], 0), *exact[j+1:]], dest)
        elif relation != "eq":
            raise ValueError("unknown population comparison")
        yield from self._count_layers(reversed(count_gates), inverse=True)
        yield from self.cx(self.reg[source], self.count_data)

    def _local_flag(self, condition, dest):
        for logical in self.program.flag(condition, dest):
            yield from super().instruction(logical)

    @staticmethod
    def _count_layers(gates, inverse):
        for kind, operands in gates:
            if kind == "h":
                # A one-site physical name denotes its translate orbit.
                yield ("h", operands[0])
            elif kind == "cost":
                yield ("star_angles", tuple((slot, -angle if inverse else angle)
                                            for slot, angle in operands))
            else:
                raise ValueError("unknown native count operation")

    def instruction(self, logical):
        if logical[0] == "count":
            yield from self._count(*logical[1:])
        else:
            yield from super().instruction(logical)

    def gates(self):
        for logical in self.program.gates():
            yield from self.instruction(logical)
        for to_head in (True, False, True):
            yield from self.incidence(self.reg["report"], to_head)
