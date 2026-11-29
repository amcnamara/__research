"""Native head-orientation broadcast using parity markers of a prescribed dyadic radius."""

from math import isqrt

from broadcasting_marker_orientations_on_the_native_cycle import MarkerBroadcastCycle
from equivariant_sparse_markers import markers
from native_marker_broadcast_gates import NativeTokenCompiler
from native_sparse_marker_pulses import marker_cost, marker_layout, native_marker_gates
from reflected_ids_on_the_native_cycle import ReflectedIDTransport


class DyadicMarkerCycle(MarkerBroadcastCycle):
    def __init__(self, k, radius=None):
        if type(k) is not int or k < 4 or k % 2:
            raise ValueError("expected an even cycle with at least four heads")
        if radius is None:
            limit = min(isqrt(k), (k-1)//2)
            radius = 1 << (limit.bit_length()-1)
        self.layout = marker_layout(k, radius)
        super().__init__(k, radius)
        self.window = min(k, 4 * radius - 3)
        self.hops = min(k, 1 + (12 * k + radius - 1) // radius)

    def candidate_mask(self, rng):
        if not self.layout.radii:
            return (1 << self.k) - 1
        raw = [tuple(rng.randrange(scale) == 0 for _ in range(self.k))
               for scale in self.layout.radii]
        return sum(bit << i for i, bit in enumerate(markers(raw)))

    def resource_bounds(self):
        layers, rotations, gates = super().resource_bounds()
        preparation, _ = marker_cost(self.k, self.spacing)
        parking = 9 * (1 + len(self.layout.raw))
        return layers + preparation + parking, rotations, gates


class NativeDyadicTokenCompiler(NativeTokenCompiler):
    """Prepare parity markers on first-path leaves, then use the token's native registers."""

    def __init__(self, program, decorated):
        super().__init__(program, decorated)
        first = {self.ports[v] for v in self.block}
        occupied = set(self.reg.values())
        available = sorted(v for v, slot in self.block.items()
                           if slot >= 3 and v not in first and v not in occupied)
        self.saved_raw = tuple(available[:len(program.layout.raw)])
        if len(self.saved_raw) != len(program.layout.raw):
            raise ValueError("native private storage cannot park all marker seeds")

    def marker_preparation(self):
        """Use independent raw inputs at the indicated leaves; other work bits start zero."""
        program = self.program
        def physical(role):
            return 1 if role == 0 else -self.blocks[role-1][0][1]
        for operation, role, *args in native_marker_gates(program.k, program.spacing):
            if operation == "row":
                yield ("row", role-1, args[0]*(6+2*self.decorated))
            else:
                yield (operation.lower(), physical(role), *args)
        for role, dest in zip(program.layout.raw, self.saved_raw):
            yield from self.swap(physical(role), dest)
        yield from self.swap(physical(program.layout.output), self.reg["candidate"])

    def instruction(self, logical):
        if logical[0] == "shift_left":
            # Every elementary gate in the shift is its own inverse.
            yield from reversed(tuple(self.shift(self.reg[logical[1]])))
        else:
            yield from super().instruction(logical)

    # After marker_preparation, initialize the token's independent one-site
    # leaders, identifiers, differences and fair orientations in its data bank.
    # The inherited gates() then emits the complete token stage, including
    # the final swap into the named heads.


class ReflectedDyadicMarkerCycle(DyadicMarkerCycle):
    """Scan IDs serially between reflecting markers, then broadcast one token per hop."""

    def __init__(self, k, radius=None):
        if type(k) is not int or k < 4 or k % 2:
            raise ValueError("expected an even cycle with at least four heads")
        if radius is None:
            limit = min(isqrt(k * (k-1).bit_length()), (k-1)//2)
            radius = 1 << (limit.bit_length()-1)
        super().__init__(k, radius)
        transport = ReflectedIDTransport(self.window, self.identifier, difference="difference")
        old_scan = set((*self.moving_id, *self.previous_id, *self.seen,
                        "moving_mark", "moving_xor"))
        names = tuple(name for name in self.names if name not in old_scan) + transport.work
        # Reserving all first-path leaves still leaves this many bare private
        # slots. Tiny cycles can use the original scan on the same dyadic marks.
        capacity = 9 * (4*self.bits-3)
        if len(names) + len(self.layout.raw) <= capacity:
            self.transport = transport
            self.previous_id = transport.previous_id
            self.names = names
        else:
            self.transport = None

    def scan(self):
        transport = self.transport
        if transport is None:
            yield from super().scan()
            return
        yield ("cx", "candidate", "mark")
        yield ("cx", "leader", "mark")
        yield ("ccx", "candidate", "leader", "mark")
        yield ("cx", "leader", self.stamp[0])
        yield ("ccx", "leader", "seed_value", "orient")
        operations = {"right": "shift", "left": "shift_left", "xor": "cx",
                      "not": "x", "and": "ccx"}
        for name, *args in transport.scan():
            yield (operations[name], *args)
        yield ("cx", transport.path_xor, "segment")
        yield ("cx", transport.valid, "found")

    def evaluate(self, gates, registers):
        for gate in gates:
            if gate[0] == "shift_left":
                name = gate[1]
                word = registers[name]
                registers[name] = (word >> 1) | ((word & 1) << (self.k-1))
            else:
                super().evaluate((gate,), registers)
        return registers

    def resource_bounds(self):
        layers, rotations, gates = super().resource_bounds()
        return layers + 24*gates["shift_left"], rotations, gates
