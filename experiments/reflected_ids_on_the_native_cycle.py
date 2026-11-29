"""Reversible serial ID transport on the native alternating-head cycle.

The marked endpoints reflect both traveling bits. An outgoing bit injected
on the right returns after 2D ticks in a gap of length D. The incoming right
bit at the right boundary still belongs to the gap on its left. All XOR,
Toffoli and shift operations in the schedule act on every translate.
"""

from collections import Counter
from math import gcd
from random import Random

from reversible_first_marker_arrivals import FirstMarkerArrivals


def _inverse(program):
    for op, *args in reversed(program):
        yield ({"right":"left", "left":"right"}.get(op, op), *args)


def _controlled_swap(control, a, b):
    yield ("xor", a, b)
    yield ("and", control, b, a)
    yield ("xor", a, b)


class ReflectedIDTransport:
    """Scan bounded gaps and decode the strictly preceding marked site's ID.

    The external mark, little-endian identifier, and optional edge-difference
    registers are preserved. All names in work must initially be zero.
    previous_id is an output view into the scan's work. path_xor, if requested,
    is the *captured* XOR on the path from the predecessor to this site.
    strict_distance is a little-endian timestamp encoding distance MINUS ONE.
    """

    def __init__(self, gap, identifier, frame=None, *, marker="mark", difference=None,
                 prefix="ids"):
        self.identifier = tuple(identifier)
        if not self.identifier:
            raise ValueError("supply at least one ID bit")
        if frame is None:
            frame = 1 << (len(self.identifier)-1).bit_length()
        if type(frame) is not int or frame < len(self.identifier) or frame & (frame-1):
            raise ValueError("the frame must be a power of two containing the ID")
        self.gap = gap
        self.frame = frame
        self.marker = marker
        self.difference = difference
        self.path_xor = prefix+".segment" if difference is not None else None
        self.start = FirstMarkerArrivals(gap, prefix+".start", 1, difference, self.path_xor, marker)
        self.stop = FirstMarkerArrivals(gap, prefix+".stop", marker=marker)
        self.forward = FirstMarkerArrivals(gap, prefix+".next", -1, marker=marker)
        self.strict_distance = self.start.timestamp
        self.valid = self.start.valid
        self.right = prefix+".right"
        self.left = prefix+".left"
        self.open = prefix+".capture"
        self.select = prefix+".select"
        self.slots = tuple(f"{prefix}.slot.{j}" for j in range(frame))
        # A free relabeling accounts for the +1 in d = start.timestamp+1.
        self.ordered = self.slots[1:] + self.slots[:1]
        self.previous_id = self.ordered[:len(self.identifier)]
        width = (2*gap).bit_length()
        self.total = tuple(f"{prefix}.sum.{j}" for j in range(width))
        self.scratch = tuple(f"{prefix}.tmp.{j}" for j in range(width))
        self.work = (self.start.work + self.stop.work + self.forward.work + self.slots +
                     self.total + self.scratch + (self.right, self.left, self.open, self.select))
        if self.path_xor is not None:
            self.work += (self.path_xor,)
        self.names = (self.marker, *self.identifier, *self.work)
        if difference is not None:
            self.names += (difference,)
        if len(set(self.names)) != len(self.names):
            raise ValueError("all transport wire names must be distinct")

    def _toggle(self, controls, target):
        """Target XOR a conjunction of signed controls, restoring the clean chain."""
        for wire, positive in controls:
            if not positive:
                yield ("not", wire)
        wires = tuple(wire for wire, _ in controls)
        if len(wires) <= 2:
            yield (("not", "xor", "and")[len(wires)], *wires, target)
        else:
            chain = [("and", wires[0], wires[1], self.scratch[0])]
            chain.extend(("and", self.scratch[i-1], wires[i+1], self.scratch[i])
                         for i in range(1, len(wires)-2))
            yield from chain
            yield ("and", self.scratch[len(wires)-3], wires[-1], target)
            yield from reversed(chain)
        for wire, positive in reversed(controls):
            if not positive:
                yield ("not", wire)

    def _increment(self, controls, shift):
        """Add 2^shift conditional on controls to the little-endian sum."""
        for bit in reversed(range(shift, len(self.total))):
            carry = tuple((wire, True) for wire in self.total[shift:bit])
            yield from self._toggle(controls + carry, self.total[bit])

    def _gap_sum(self):
        # D = (strict predecessor time + 1) + nonstrict distance to the next mark.
        for wire, target in zip(self.strict_distance, self.total):
            yield ("xor", wire, target)
        yield from self._increment((), 0)
        yield from self._increment(((self.marker, False),), 0)
        for j, wire in enumerate(self.forward.timestamp):
            yield from self._increment(((self.marker, False), (wire, True)), j)

    def _timeline(self):
        h = self.frame
        walks = ((self.start, 0), (self.forward, 0), (self.stop, h))
        for t in range(self.gap+h+1):
            for walk, offset in walks:
                if t == offset:
                    yield from walk.launch()
                elif 1 <= t-offset <= self.gap:
                    yield from walk.before(t-offset)
            if 1 <= t <= self.gap:
                yield ("xor", self.start.hit, self.open)
            if 1 <= t-h <= self.gap:
                yield ("xor", self.stop.hit, self.open)
            if 0 < t < self.gap+h:
                # Arrival at the right endpoint is read BEFORE reflection.
                yield ("and", self.open, self.right, self.slots[t % h])
            for walk, offset in walks:
                if 1 <= t-offset <= self.gap:
                    yield from walk.after(t-offset)
            if t < self.gap+h-1:
                yield from _controlled_swap(self.marker, self.right, self.left)
                if t < len(self.identifier):
                    yield ("and", self.marker, self.identifier[t], self.right)
                yield ("right", self.right)
                yield ("left", self.left)
        for walk, _ in walks:
            yield from walk.finish()

    def _decode(self):
        # The fixed slot clock stored Y[j] at (d+j) mod h. Rotate locally,
        # using the shared shift schedule and the site's own distance bits.
        h = self.frame
        for bit, control in enumerate(self.strict_distance[:h.bit_length()-1]):
            step = 1 << bit
            cycles = gcd(h, step)
            for start in range(cycles):
                a = start
                for _ in range(h//cycles-1):
                    b = (a+step) % h
                    yield from _controlled_swap(control, self.ordered[a], self.ordered[b])
                    a = b
        if h <= 2:
            return
        addition = tuple(self._gap_sum())
        yield from addition
        # The reflected stream satisfies Y[j] = F[j] XOR Y[j-2D], with
        # zero prehistory. Descending j leaves that older Y[j-2D] intact.
        for gap in range(1, min(self.gap, (h-1)//2)+1):
            pattern = tuple((wire, (gap >> j) & 1) for j, wire in enumerate(self.total))
            yield from self._toggle(pattern, self.select)
            for j in reversed(range(2*gap, h)):
                yield ("and", self.select, self.ordered[j-2*gap], self.ordered[j])
            yield from self._toggle(pattern, self.select)
        yield from _inverse(addition)

    def scan(self):
        yield from self._timeline()
        yield from self._decode()

    def resources(self):
        """Logical gate inventory and exact per-site wire count, including inputs."""
        return len(self.names), Counter(gate[0] for gate in self.scan())


def _apply(k, state, gates):
    mask = (1 << k)-1
    for op, a, *rest in gates:
        if op == "not":
            state[a] ^= mask
        elif op == "xor":
            state[rest[0]] ^= state[a]
        elif op == "and":
            state[rest[1]] ^= state[a] & state[rest[0]]
        elif op == "right":
            state[a] = ((state[a] << 1) & mask) | (state[a] >> (k-1))
        elif op == "left":
            state[a] = (state[a] >> 1) | ((state[a] & 1) << (k-1))
        else:
            raise ValueError("unknown native transport primitive")


def _reference(k, marks):
    dist = [next(d for d in range(1,k+1) if marks >> ((i-d) % k) & 1) for i in range(k)]
    ahead = [next(d for d in range(k) if marks >> ((i+d) % k) & 1) for i in range(k)]
    return dist, [a+b for a, b in zip(dist, ahead)]


def _check_waves():
    # A direct scalar per-gap convolution, independent of timestamps/decoder.
    rng = Random(928741)
    cases = arrivals = 0
    for k in (4, 6, 8):
        for marks in range(1, 1 << k):
            dist, gaps = _reference(k, marks)
            for h in (1, 4, 16):
                frame = [rng.getrandbits(h) for _ in range(k)]
                right = left = 0
                mask = (1 << k)-1
                for t in range(k+h):
                    for i in range(k):
                        j = t-dist[i]
                        source = frame[(i-dist[i]) % k]
                        correct = 0
                        while j >= 0:
                            correct ^= (source >> j) & 1
                            j -= 2*gaps[i]
                        assert ((right >> i) & 1) == correct
                        arrivals += 1
                    swap = marks & (right ^ left)
                    left ^= swap
                    right ^= swap
                    if t < h:
                        right ^= marks & sum(((word >> t) & 1) << i for i, word in enumerate(frame))
                    right = ((right << 1) & mask) | (right >> (k-1))
                    left = (left >> 1) | ((left & 1) << (k-1))
                cases += 1
    return cases, arrivals


def _check_scan():
    rng = Random(1824351)
    cases = reversed_cases = padded = 0
    for k, width in ((4, 1), (4, 3), (6, 5), (8, 12), (10, 17)):
        ids = tuple(f"id{j}" for j in range(width))
        mask = (1 << k)-1
        masks = (list(range(1, mask+1)) if k <= 6 else
                 [mask, *[1 << j for j in range(k)], mask//3, mask//3*2,
                  *[rng.randrange(1, mask+1) for _ in range(64)]])
        programs = {}
        for index, marks in enumerate(masks):
            d, gaps = _reference(k, marks)
            horizon = max(gaps) if index % 2 else k
            if horizon not in programs:
                circuit = ReflectedIDTransport(horizon, ids, difference="D")
                programs[horizon] = circuit, tuple(circuit._timeline()), tuple(circuit._decode())
            circuit, timeline, decode = programs[horizon]
            data = [rng.getrandbits(width) for _ in range(k)]
            differences = rng.getrandbits(k)
            state = dict.fromkeys(circuit.names, 0)
            state.update(mark=marks, D=differences)
            for j, w in enumerate(ids):
                state[w] = sum(((x >> j) & 1) << i for i, x in enumerate(data))
            original = state.copy()
            _apply(k, state, timeline)
            assert state[circuit.open] == 0
            for i in range(k):
                source = data[(i-d[i]) % k]
                for j in range(circuit.frame):
                    echo = sum((source >> v) & 1 for v in range(j, -1, -2*gaps[i])) % 2
                    assert state[circuit.slots[(d[i]+j) % circuit.frame]] >> i & 1 == echo
            _apply(k, state, decode)
            assert all(state[w] == 0 for w in (*circuit.scratch, *circuit.total, circuit.select))
            for i in range(k):
                own = sum(((state[w] >> i) & 1) << j for j, w in enumerate(circuit.ordered))
                assert own == data[(i-d[i]) % k]
                encoded = sum(((state[w] >> i) & 1) << j for j, w in enumerate(circuit.strict_distance))
                assert encoded == d[i]-1 and state[circuit.valid] >> i & 1
                path = sum((differences >> ((i-j) % k)) & 1 for j in range(1, d[i]+1)) % 2
                assert state[circuit.path_xor] >> i & 1 == path
            if index % 9 == 0:
                _apply(k, state, _inverse(decode))
                _apply(k, state, _inverse(timeline))
                assert state == original
                reversed_cases += 1
            padded += (width != circuit.frame)
            cases += 1
    return cases, reversed_cases, padded


if __name__ == "__main__":
    print("Reflection geometries/frames and individual incoming bits", *_check_waves())
    print("Reversible ID scans, complete inverses, zero-padded frames", *_check_scan())
