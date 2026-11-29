"""Reversible token circuit on the original native alternating-head ring."""

from collections import Counter
from random import SystemRandom

from alternating_heads_in_native_phases import cycle_clauses
from check_sat_loss_at_five_row_junctions import print_native


class MarkerBroadcastCycle:
    """One common program at every site; a register is one bit at each translate."""

    def __init__(self, k, spacing):
        if k < 4 or k%2 or not 1 <= spacing <= k:
            raise ValueError("expected an even ring and a positive spacing through k")
        self.k = k
        self.spacing = spacing
        self.bits = (k-1).bit_length()
        self.window = min(k, spacing*(self.bits+4))
        self.hops = min(k, 1+(8*k+spacing-1)//spacing)
        self.identifier = self.bank("id", 2*self.bits)
        self.moving_id = self.bank("moving_id", 2*self.bits)
        self.previous_id = self.bank("previous_id", 2*self.bits)
        self.message_id = self.bank("message_id", 2*self.bits)
        self.seen = self.bank("first_time", self.bits+1)
        self.stamp = self.bank("token_time", self.bits+1)
        self.scratch = self.bank("and_scratch", 2*self.bits+2)
        self.singles = ("candidate", "leader", "seed_value", "difference", "mark", "orient",
                        "output", "moving_mark", "moving_xor", "segment", "found", "take",
                        "sender", "sending_bit", "present", "message_value", "reached", "value")
        self.names = (*self.singles, *self.identifier, *self.moving_id, *self.previous_id,
                      *self.message_id, *self.seen, *self.stamp, *self.scratch)

    @staticmethod
    def bank(name, size):
        return tuple(f"{name}_{i}" for i in range(size))

    @staticmethod
    def equals(wires, value):
        return [(wire, value >> j & 1) for j, wire in enumerate(wires)]

    def flag(self, controls, target):
        """Toggle target at this pattern and restore all scratch to zero."""
        controls = tuple(controls)
        negative = [name for name, wanted in controls if not wanted]
        for name in negative:
            yield ("x", name)
        names = [name for name, _ in controls]
        if len(names) <= 2:
            yield (("x","cx","ccx")[len(names)], *names, target)
        else:
            scratch = self.scratch[:len(names)-2]
            chain = [("ccx", names[0], names[1], scratch[0])]
            chain.extend(("ccx", scratch[j-1], names[j+1], scratch[j])
                         for j in range(1,len(scratch)))
            yield from chain
            yield ("ccx", scratch[-1], names[-1], target)
            yield from reversed(chain)
        for name in reversed(negative):
            yield ("x", name)

    def time_flag(self, guards, time_bank, value):
        """A transposition between zero and value preserves this predicate."""
        for t in (0, value):
            yield from self.flag([*guards, *self.equals(time_bank, t)], "take")

    def scan(self):
        yield ("cx", "candidate", "mark")
        yield ("cx", "leader", "mark")
        yield ("ccx", "candidate", "leader", "mark")
        yield ("cx", "leader", self.stamp[0])
        yield ("ccx", "leader", "seed_value", "orient")
        yield ("cx", "mark", "moving_mark")
        for x, y in zip(self.identifier, self.moving_id):
            yield ("cx", x, y)

        for t in range(1, self.window+1):
            yield ("cx", "difference", "moving_xor")
            for name in ("moving_mark", "moving_xor", *self.moving_id):
                yield ("shift", name)
            condition = (("moving_mark", 1),)
            yield from self.time_flag(condition, self.seen, t)
            for x, y in zip(self.moving_id, self.previous_id):
                yield ("ccx", "take", x, y)
            yield ("ccx", "take", "moving_xor", "segment")
            for j, wire in enumerate(self.seen):
                if t >> j & 1:
                    yield ("cx", "take", wire)
            yield from self.time_flag(condition, self.seen, t)
        yield ("x", "found")
        yield from self.flag(self.equals(self.seen, 0), "found")

    def message(self):
        yield ("broadcast", "sender", "present")
        for local, received in (*zip(self.identifier, self.message_id),
                                ("orient", "message_value")):
            yield ("ccx", "sender", local, "sending_bit")
            yield ("broadcast", "sending_bit", received)
            yield ("ccx", "sender", local, "sending_bit")

    def receiver_flag(self):
        for msg, prev in zip(self.message_id, self.previous_id):
            yield ("cx", msg, prev)
        yield from self.flag([("present",1), ("found",1), *self.equals(self.previous_id,0)],
                             "reached")
        for msg, prev in zip(self.message_id, self.previous_id):
            yield ("cx", msg, prev)

    def hop(self, t):
        yield from self.flag(self.equals(self.stamp,t), "sender")
        yield from self.message()
        yield from self.receiver_flag()
        yield ("cx", "message_value", "value")
        yield ("cx", "segment", "value")
        yield ("ccx", "reached", "value", "output")

        condition = (("reached",1), ("mark",1))
        yield from self.time_flag(condition, self.stamp, t+1)
        yield ("ccx", "take", "value", "orient")
        for j, wire in enumerate(self.stamp):
            if (t+1) >> j & 1:
                yield ("cx", "take", wire)
        yield from self.time_flag(condition, self.stamp, t+1)

        yield ("cx", "segment", "value")
        yield ("cx", "message_value", "value")
        yield from self.receiver_flag()
        yield from self.message()
        yield from self.flag(self.equals(self.stamp,t), "sender")

    def gates(self):
        yield from self.scan()
        for t in range(1,self.hops+1):
            yield from self.hop(t)

    def evaluate(self, gates, registers):
        """Apply the exact basis permutation, bit-sliced over the k translates."""
        all_sites = (1 << self.k)-1
        for op, *v in gates:
            if op == "x":
                registers[v[0]] ^= all_sites
            elif op == "cx":
                registers[v[1]] ^= registers[v[0]]
            elif op == "ccx":
                registers[v[2]] ^= registers[v[0]] & registers[v[1]]
            elif op == "shift":
                word = registers[v[0]]
                registers[v[0]] = ((word << 1) & all_sites) | (word >> (self.k-1))
            elif op == "broadcast":
                if registers[v[0]].bit_count() % 2:
                    registers[v[1]] ^= all_sites
            else:
                raise ValueError(f"unknown operation {op}")
        return registers

    def initial(self, candidates, leaders, values, differences, ids):
        all_sites = (1 << self.k)-1
        if len(ids) != self.k or any(not 0 <= x < 1 << len(self.identifier) for x in ids):
            raise ValueError("one identifier of the specified width is required per site")
        if any(not 0 <= m <= all_sites for m in (candidates,leaders,values,differences)):
            raise ValueError("register exceeds ring size")
        state = dict.fromkeys(self.names,0)
        state.update(candidate=candidates, leader=leaders, seed_value=values, difference=differences)
        for j, name in enumerate(self.identifier):
            state[name] = sum(((x>>j)&1) << i for i,x in enumerate(ids))
        return state

    def successful(self, candidates, leaders, differences, ids):
        if leaders.bit_count() != 1 or differences.bit_count()%2:
            return False
        marks = [i for i in range(self.k) if (candidates|leaders) >> i & 1]
        if len(marks) > self.hops or len({ids[i] for i in marks}) < len(marks):
            return False
        gaps = [y-x for x,y in zip(marks, (*marks[1:],marks[0]+self.k))]
        return max(gaps) <= self.window

    def candidate_mask(self, rng):
        return sum((rng.randrange(self.spacing)==0) << i for i in range(self.k))

    def draw(self, target, rng=None, exact=False):
        """One circuit and exact target conditional filling, or exact heralded rejection."""
        if target.k != self.k:
            raise ValueError("target and circuit must share the same ring")
        rng = SystemRandom() if rng is None else rng
        odds = target.wall_odds
        while True:
            ids = [rng.getrandbits(len(self.identifier)) for _ in range(self.k)]
            candidates = self.candidate_mask(rng)
            leaders = sum((rng.randrange(self.k)==0) << i for i in range(self.k))
            diff = sum((rng.randrange(odds.numerator+odds.denominator)>=odds.numerator) << i
                       for i in range(self.k))
            values = rng.getrandbits(self.k)
            state = self.initial(candidates,leaders,values,diff,ids)
            output = self.evaluate(self.gates(),state)["output"]
            if not exact or self.successful(candidates,leaders,diff,ids):
                return target.complete(tuple(output>>i & 1 for i in range(self.k)), rng)

    def printed_roles(self, decorated):
        """Map each logical wire, access port, and bus pulse to literal printed names."""
        clauses = cycle_clauses(self.k)
        anchor, _, blocks = print_native(clauses, decorated)
        source_count = anchor-1
        allocations = []
        for i in range(self.k):
            start = 4*self.bits*i
            group = blocks[start:start+4*self.bits]
            available = []
            ports = {}
            for block in group[3:]:
                local = sorted({abs(v) for row in block for v in row if abs(v)>source_count
                                and abs(v)!=anchor})
                available.extend(local)
                for v in local:
                    ports[v] = -block[0][1]
            if len(self.names)>len(available):
                raise ValueError("native private storage exhausted")
            allocations.append((dict(zip(self.names,available)),ports,
                                (group[0][0], group[0][6+2*decorated]),
                                (group[1][-3],group[2][-3])))
        return anchor, allocations

    def resource_bounds(self):
        """Upper bounds in named cost layers; all translates are executed in parallel."""
        counts = Counter(gate[0] for gate in self.gates())
        # A local CX through the clean head costs three pulses, a Toffoli 18.
        # Shifting a stored bit also needs two swaps into/out of the dedicated leaf.
        # A broadcast copies its donor and swaps its receiver before and after three stars.
        layers = 3*counts["cx"] + 18*counts["ccx"] + 24*counts["shift"] + 27*counts["broadcast"] + 3
        return layers, 4*counts["broadcast"], counts
