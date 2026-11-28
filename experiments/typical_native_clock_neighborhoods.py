"""Compare the literal printed ports with a size-independent local torus oracle."""

from collections import Counter
from functools import cache
from random import Random

from cold_native_port_histories import PrintedCycle


class FiniteTorus:
    def __init__(self, side):
        assert side % 6 == 0
        self.side = side

    def raw_half(self, h):
        return h[0] < self.side // 2

    def residue(self, h):
        return h[1] % 3

    def half_turn(self, h):
        return ((h[0] + self.side // 2) % self.side, h[1])

    def lex_step(self, h, delta, source=False):
        side = self.side
        height = side // 2 if source else side
        base = h[0] // height * height
        index = ((h[0] - base)*side + h[1] + delta) % (height*side)
        i, j = divmod(index, side)
        return base + i, j

    def shear(self, h, move, reverse=False):
        axis, offset = divmod(move, 2)
        result = list(h)
        change = 2*h[1-axis] + offset
        result[axis] = (h[axis] + (-change if reverse else change)) % self.side
        return tuple(result)

    def probe_host(self, h):
        return h == (0, 0)


class AffineTorus:
    # Each coordinate stores two linear coefficients, a microscopic shift, and a half-turn.
    root = ((1, 0, 0, 0), (0, 1, 0, 0))

    def __init__(self, numerators, denominator, residues):
        self.point = numerators
        self.denominator = denominator
        self.residues = residues

    def raw_half(self, h):
        a, b, _, half = h[0]
        total = a*self.point[0] + b*self.point[1] + half*(self.denominator//2)
        return total % self.denominator < self.denominator // 2

    def residue(self, h):
        a, b, offset, _ = h[1]
        return (a*self.residues[0] + b*self.residues[1] + offset) % 3

    def half_turn(self, h):
        a, b, offset, half = h[0]
        return (a, b, offset, 1-half), h[1]

    def lex_step(self, h, delta, source=False):
        a, b, offset, half = h[1]
        return h[0], (a, b, offset + delta, half)

    def shear(self, h, move, reverse=False):
        axis, offset = divmod(move, 2)
        scale = -1 if reverse else 1
        a, b, delta, half = h[axis]
        u, v, other, _ = h[1-axis]
        result = list(h)
        result[axis] = (a + 2*scale*u, b + 2*scale*v,
                        delta + scale*(2*other + offset), half)
        return tuple(result)

    def probe_host(self, h):
        return False

    def finite_root(self, side):
        return tuple(3*((side*p) // (3*self.denominator)) + r
                     for p, r in zip(self.point, self.residues))

    def evaluate(self, h, root, side):
        return tuple((a*root[0] + b*root[1] + offset + half*(side//2)) % side
                     for a, b, offset, half in h)


class PortMap:
    def __init__(self, geometry):
        self.g = geometry
        self.rooms = cache(self._rooms)
        self.controls = cache(self._controls)
        self.incident = cache(self._incident)

    def _rooms(self, h):
        labels = ["reward", "pin"] if self.g.raw_half(h) else [
            "reward", "guard0", "guard1", "guard2", "guard3", "tail"]
        for m in range(4):
            if self.g.shear(h, m) != h:
                labels.extend((f"edge{2*m}", f"edge{2*m+1}"))
        if self.g.probe_host(h):
            labels.append("probe")
        return tuple(labels)

    def _controls(self, room):
        h, label = room
        t = (h, "selector")
        if label == "reward":
            return (t, (h, "reward")), (0, 1)
        if label == "pin":
            return (t, (h, "raw")), (0, 1)
        if label == "probe":
            return (t,), (0,)
        if label.startswith("edge"):
            move, reverse = divmod(int(label[4:]), 2)
            other = self.g.shear(h, move), "selector"
            return ((other, t) if reverse else (t, other)), (1, 0)
        root = self.g.half_turn(h)
        raws = [(self.g.lex_step(root, k, source=True), "raw") for k in range(3)]
        first = int(self.g.residue(root) == 0)
        if label == "tail":
            return ((h, "gate"), *(raws[j] for j in range(3) if j != first)), (1, 0, 0)
        host, negated = divmod(int(label[5:]), 2)
        return (t, raws[first], (h, "gate")), (host, 1-negated, 1-(host & negated))

    def endpoints(self, room):
        h, label = room
        return (h, ("left", label)), (h, ("right", label))

    def _incident(self, port):
        h, kind = port
        if isinstance(kind, tuple):
            return ((h, kind[1]),)
        candidates = {h}
        if kind == "selector":
            candidates.update(self.g.shear(h, j, reverse=True) for j in range(4))
        if kind == "raw":
            clause = self.g.half_turn(h)
            candidates.update(self.g.lex_step(clause, -j, source=True) for j in range(3))
        return tuple((site, label) for site in candidates for label in self.rooms(site)
                     if port in self.controls((site, label))[0])

    def across_connector(self, port):
        h, (end, label) = port
        delta = -1 if end == "left" else 1
        labels = self.rooms(h)
        index = labels.index(label) + delta
        if 0 <= index < len(labels):
            other = (h, labels[index])
        else:
            neighbor = self.g.lex_step(h, delta)
            other = neighbor, self.rooms(neighbor)[-1 if delta < 0 else 0]
        return self.endpoints(other)[1 if delta < 0 else 0]

    def neighbors(self, port):
        result = set()
        for room in self.incident(port):
            result.update(self.controls(room)[0])
            result.update(self.endpoints(room))
        if isinstance(port[1], tuple):
            result.add(self.across_connector(port))
        result.discard(port)
        return result


def check_printed(side):
    n = side**2 // 2
    compiled = PrintedCycle(n, 1, 2, 2)
    ports = PortMap(FiniteTorus(side))
    addresses = {}
    ordered_rooms = []
    for i in range(side):
        for j in range(side):
            h = i, j
            k = i*side+j
            addresses[h, "selector"] = 2*n+k
            addresses[h, "reward"] = 4*n+k
            addresses[h, "raw" if k < n else "gate"] = k
            for label in ports.rooms(h):
                room = h, label
                r = len(ordered_rooms)
                ordered_rooms.append(room)
                left, right = ports.endpoints(room)
                addresses[left] = compiled.starts[r]
                addresses[right] = compiled.starts[r] + 3*compiled.rows[r].copies-1
    assert len(ordered_rooms) == len(compiled.rows)
    for room, row in zip(ordered_rooms, compiled.rows):
        controls, forbidden = ports.controls(room)
        assert tuple(addresses[v] for v in controls) == row.controls
        assert forbidden == row.forbidden and row.probe == (room[1] == "probe")
        assert row.copies == 1 + room[1].startswith("edge")
    for v, index in addresses.items():
        assert {addresses[u] for u in ports.neighbors(v)} == compiled.port_neighbors[index]
    return len(ordered_rooms), len(addresses)


def compare_ball(symbolic, finite, radius):
    model, actual = PortMap(symbolic), PortMap(finite)
    root = symbolic.finite_root(finite.side)

    def project(node):
        h, label = node
        return symbolic.evaluate(h, root, finite.side), label

    layer = {(symbolic.lex_step(symbolic.root, j, source=True), "raw") for j in range(3)}
    if {project(v) for v in layer} != {(finite.lex_step(root, j, source=True), "raw")
                                       for j in range(3)}:
        return False, 0
    reached = set()
    for _ in range(radius):
        new = set()
        for v in layer:
            fv = project(v)
            su = model.neighbors(v)
            if {project(w) for w in su} != actual.neighbors(fv):
                return False, len(reached)
            local_rooms = model.incident(v)
            if {project(room) for room in local_rooms} != set(actual.incident(fv)):
                return False, len(reached)
            for room in local_rooms:
                controls, forbidden = model.controls(room)
                if (tuple(project(w) for w in controls), forbidden) != actual.controls(project(room)):
                    return False, len(reached)
            new.update(su)
        reached.update(layer)
        layer = new - reached
    reached.update(layer)
    return len(reached) == len({project(v) for v in reached}), len(reached)


def check_coupling():
    rng = Random(19687)
    prime = 2**61 - 1
    totals = Counter()
    for _ in range(16):
        point = rng.randrange(prime), 2*rng.randrange(prime)
        residues = rng.randrange(3), rng.randrange(3)
        model = AffineTorus(point, 2*prime, residues)
        for move in range(4):
            assert model.shear(model.shear(model.root, move), move, reverse=True) == model.root
        assert model.shear(model.root, 0) != model.shear(model.root, 1)
        for side in (6, 384, 6*10**6):
            agree, count = compare_ball(model, FiniteTorus(side), 3)
            totals[side, agree] += 1
            if agree:
                totals["ports"] += count
    assert totals[6, False] == 16 and totals[384, True] == 8 and totals[6*10**6, True] == 16
    return totals


if __name__ == "__main__":
    checks = [check_printed(side) for side in (6, 12)]
    results = check_coupling()
    print(f"Verified {sum(r for r, _ in checks):,} literal rooms and "
          f"{sum(p for _, p in checks):,} compiled port neighborhoods.")
    print(f"Verified 48 coupled three-root balls. Agreement at sides 6, 384, "
          f"and 6,000,000 was {results[6, True]}, {results[384, True]}, "
          f"and {results[6*10**6, True]} of 16, with "
          f"{results['ports']:,} port labels in the matched balls.")
