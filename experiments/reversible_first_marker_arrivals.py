"""Clocked, reversible first arrivals on a marked ring.

Edge D[i] joins sites i and i+1. A marked site receives its strictly previous
mark's front, including the full circumference when there is only one mark.
At each tick callers may read the hit bit before the circuit absorbs the front.
All gates act on every translate in parallel. Run this module for exact checks.
"""

from collections import Counter
from random import Random


class FirstMarkerArrivals:
    def __init__(self, gap, prefix, direction=1, difference=None, capture=None,
                 marker="mark"):
        if type(gap) is not int or gap < 1 or direction not in (-1, 1):
            raise ValueError("expected a positive clock horizon and direction ±1")
        if capture is not None and difference is None:
            raise ValueError("capturing a path XOR requires a difference register")
        self.gap = gap
        self.direction = direction
        self.marker = marker
        self.difference = difference
        self.capture = capture
        bits = (gap-1).bit_length()
        self.size = 1 << bits
        self.front = f"{prefix}.front"
        self.hit = f"{prefix}.hit"
        self.stack = tuple(f"{prefix}.block.{j}" for j in range(bits+1))
        self.timestamp = tuple(f"{prefix}.time.{j}" for j in range(bits))
        self.valid = self.stack[-1]
        self.path_xor = f"{prefix}.path_xor" if difference is not None else None
        work = (self.front, self.hit, *self.stack, *self.timestamp)
        self.work = work if self.path_xor is None else (*work, self.path_xor)
        registers = (*self.work, marker, difference, capture)
        named = [wire for wire in registers if wire is not None]
        if len(set(named)) != len(named):
            raise ValueError("inputs, output and work registers must be distinct")

    def launch(self):
        """All work fields start at zero. Inputs and an XOR capture may be dirty."""
        yield ("xor", self.marker, self.front)

    def before(self, t):
        """Advance to elapsed tick t. The hit and path_xor are ready for readout."""
        if not 1 <= t <= self.gap:
            raise ValueError("tick must be within the real observation window")
        shift = "right" if self.direction == 1 else "left"
        yield (shift, self.front)
        if self.path_xor is not None:
            # Moving right charges the outgoing edge, moving left the incoming one.
            if self.direction == 1:
                yield ("xor", self.difference, self.path_xor)
            yield (shift, self.path_xor)
            if self.direction == -1:
                yield ("xor", self.difference, self.path_xor)
        yield ("xor", self.front, self.hit)

    def _compress(self, t):
        # Stack j holds a completed left sibling covering 2**j clock ticks.
        # 'hit' holds its right sibling. Globally at most one observed bit is 1.
        j = 0
        while t % (2 << j) == 0:
            left = self.stack[j]
            address = self.timestamp[j]
            yield ("xor", self.hit, left)
            yield ("xor", self.hit, address)
            yield ("and", left, address, self.hit)
            # hit is now zero. Move the merged parent into it, clearing left.
            yield ("xor", left, self.hit)
            yield ("xor", self.hit, left)
            j += 1
        # This stack slot is empty. Stash the parent and restore hit to zero.
        yield ("xor", self.hit, self.stack[j])
        yield ("xor", self.stack[j], self.hit)

    def after(self, t):
        """Capture the path XOR, absorb at marked sites and consume the hit bit."""
        if not 1 <= t <= self.gap:
            raise ValueError("tick must be within the real observation window")
        if self.capture is not None:
            yield ("and", self.hit, self.path_xor, self.capture)
        yield ("and", self.marker, self.hit, self.front)
        yield from self._compress(t)

    def finish(self):
        """Close partial dyadic blocks. A hit at t is encoded as valid=1, time=t−1."""
        for t in range(self.gap+1, self.size+1):
            yield from self._compress(t)

    def gates(self, on_hit=None):
        """Optional on_hit(t, hit_wire) emits controlled readout gates before absorption."""
        yield from self.launch()
        for t in range(1, self.gap+1):
            yield from self.before(t)
            if on_hit is not None:
                yield from on_hit(t, self.hit)
            yield from self.after(t)
        yield from self.finish()

    def resources(self):
        """Exact counts for the base schedule, including timestamp finalization.

        With b=ceil(log2(gap)) there are 2b+3 work bits, plus a path-XOR
        accumulator when requested. The binary tree has 2**b leaves and
        2**b-1 merges. Each leaf stashes a carry with two XORs and each merge
        uses five gates. Real ticks use three gates plus two for an optional
        path XOR and one for optional capture. Launch uses a single XOR.
        The first-path compiler uses three row pulses per XOR, 18 per Toffoli
        and six per shift. This price assumes the fields occupy endpoint leaves
        and that the mediating head is clean. The readout hook is extra.
        """
        counts = Counter(g[0] for g in self.gates())
        pulses = 3*counts["xor"] + 18*counts["and"] + 6*(counts["left"]+counts["right"])
        return len(self.work), counts, pulses


def _apply(k, state, gates):
    mask = (1 << k)-1
    for op, *w in gates:
        if op == "xor":
            state[w[1]] ^= state[w[0]]
        elif op == "and":
            state[w[2]] ^= state[w[0]] & state[w[1]]
        elif op == "right":
            word = state[w[0]]
            state[w[0]] = ((word << 1) & mask) | (word >> (k-1))
        elif op == "left":
            word = state[w[0]]
            state[w[0]] = (word >> 1) | ((word & 1) << (k-1))
        else:
            raise ValueError(f"unknown operation {op}")


def _inverse(gates):
    for op, *w in reversed(gates):
        yield ({"right": "left", "left": "right"}.get(op, op), *w)


def _expected(k, marks, edges, direction, horizon):
    hits = [0]*(horizon+1)
    parity = 0
    for dst in range(k):
        path = 0
        for t in range(1, horizon+1):
            src = (dst-direction*t) % k
            edge = src if direction == 1 else (src-1) % k
            path ^= (edges >> edge) & 1
            if marks >> src & 1:
                hits[t] |= 1 << dst
                parity |= path << dst
                break
    return hits, parity


def _check():
    cases = interleavings = roundtrips = 0
    rng = Random(80973)
    for k in (4, 5, 8):
        mask = (1 << k)-1
        words = ((marks, edges) for marks in range(mask+1) for edges in range(mask+1))
        if k == 8:
            words = ((rng.getrandbits(k), rng.getrandbits(k)) for _ in range(128))
        for marks, edges in words:
            horizon = 1+(marks+edges) % (k+2)
            offset = (marks ^ edges) % (horizon+1)
            walks = [FirstMarkerArrivals(horizon, "left_start", 1, "D", "a"),
                     FirstMarkerArrivals(horizon, "right_start", -1, "D", "b")]
            state = dict.fromkeys(walks[0].work+walks[1].work, 0)
            state.update(mark=marks, D=edges, a=mask, b=mask)
            state["hook_0"] = state["hook_1"] = 0
            expected = [_expected(k, marks, edges, walk.direction, horizon) for walk in walks]
            trace = []
            for clock in range(offset+horizon+1):
                for index, (walk, launch) in enumerate(zip(walks, (0, offset))):
                    t = clock-launch
                    steps = ()
                    if t == 0:
                        steps = tuple(walk.launch())
                    elif 1 <= t <= horizon:
                        before = tuple(walk.before(t))
                        _apply(k, state, before)
                        trace.extend(before)
                        assert state[walk.hit] == expected[index][0][t]
                        # Independent downstream consumer, evaluated on the live front.
                        steps = (("and", walk.hit, "D", f"hook_{index}"), *walk.after(t))
                    _apply(k, state, steps)
                    trace.extend(steps)
            for index, walk in enumerate(walks):
                steps = tuple(walk.finish())
                _apply(k, state, steps)
                trace.extend(steps)
                hits, path = expected[index]
                assert state[walk.capture] == mask ^ path
                assert state[walk.valid] == sum(hits) and state[walk.hit] == 0
                assert state[f"hook_{index}"] == edges & sum(hits)
                for j, wire in enumerate(walk.timestamp):
                    assert state[wire] == sum(h for t,h in enumerate(hits[1:]) if t >> j & 1)
                assert all(state[wire] == 0 for wire in walk.stack[:-1])
                cases += 1
            _apply(k, state, _inverse(trace))
            assert all(state[wire] == 0 for walk in walks for wire in walk.work)
            assert state["a"] == state["b"] == mask and state["D"] == edges
            assert state["mark"] == marks and state["hook_0"] == state["hook_1"] == 0
            interleavings += 1
    for horizon in range(1, 130):
        for direction in (1, -1):
            walk = FirstMarkerArrivals(horizon, "test", direction)
            work, counts, _ = walk.resources()
            assert work == 2*(horizon-1).bit_length()+3
            assert sum(counts.values()) == 1+3*horizon+7*walk.size-5
            gates = tuple(walk.gates())
            saved = {wire: rng.randrange(256) for wire in (*walk.work, walk.marker)}
            state = saved.copy()
            _apply(8, state, gates)
            _apply(8, state, _inverse(gates))
            assert state == saved
            roundtrips += 1
    # Compare the pulse price against the existing literal endpoint compiler.
    from native_sparse_marker_pulses import _native_step
    for gap in (1, 2, 3, 8):
        for direction in (1, -1):
            walk = FirstMarkerArrivals(gap, "pulse", direction, "D", "result")
            fields = (walk.marker, walk.difference, walk.capture, *walk.work)
            layout = {wire: j for j, wire in enumerate(fields, 1)}
            actual = 0
            for op, *wires in walk.gates():
                step = (op, *(layout[wire] for wire in wires))
                actual += sum(pulse[0] == "row" for pulse in _native_step(step))
            assert actual == walk.resources()[2]
    return cases, interleavings, roundtrips


if __name__ == "__main__":
    cases, interleavings, roundtrips = _check()
    print(f"{cases} directed arrival and path-XOR histories, {interleavings} staggered launches,"
          f" {roundtrips} dirty reversible circuits")
