"""Test the residue information available to cold selectors on the ordered native torus."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
from math import factorial
from random import Random

from cold_native_port_histories import PrintedCycle
from sampler_cut_mixtures import mgg_edges
from transposing_a_strict_selector_majority import selector
from typical_native_clock_neighborhoods import AffineTorus, FiniteTorus, PortMap


def tile_mismatch_floor(side, width, label):
    if width % 3 or side % (2 * width):
        raise ValueError("the tile width must divide the half side and be divisible by three")
    counts = defaultdict(lambda: [0, 0])
    for i, j in product(range(side), repeat=2):
        counts[i // width, j // width, i % 3, j % 3][label(i, j)] += 1
    return sum(min(bits) for bits in counts.values())


def check_floors():
    cases = 0
    for side in (12, 24, 36, 48, 60, 72, 96):
        for width in range(6, side // 2 + 1, 6):
            if side % (2 * width):
                continue
            for transposed in (False, True):
                for di, dj in ((0, 0), (3, 0), (1, 2), (0, 5)):
                    floor = tile_mismatch_floor(
                        side, width, lambda i, j: selector(i + di, j + dj, transposed))
                    assert 9 * floor == side**2
                    cases += 1
            rng = Random(side + width)
            modes = {(i, j): (rng.randrange(6), rng.randrange(6), rng.randrange(2))
                     for i, j in product(range(side // width), repeat=2)}

            def tiled(i, j):
                di, dj, transpose = modes[i // width, j // width]
                return selector(i + di, j + dj, transpose)

            assert tile_mismatch_floor(side, width, tiled) * 9 == side**2
            assert tile_mismatch_floor(side, width, lambda i, j: i % 2) * 2 == side**2
            assert tile_mismatch_floor(side, width, lambda i, j: j % 3 == 2) == 0
            cases += 3
    mixtures = 0
    for bits in product((0, 1), repeat=4):
        curve = [sum((1 - p if bit else p) for bit in bits)
                 for p in (Fraction(i, 16) for i in range(17))]
        assert min(curve) == min(sum(bits), 4 - sum(bits))
        mixtures += len(curve)
    return cases, mixtures


def address(symbolic, root, side, item):
    host, label = item
    return symbolic.evaluate(host, root, side), label


def selector_ball(symbolic, model, actual, root, radius):
    """Check ordered native control tuples, literal truth patterns, and port identifications."""
    side = actual.g.side
    project = lambda item: address(symbolic, root, side, item)
    layer = {(symbolic.root, "selector")}
    seen = set()
    for _ in range(radius):
        following = set()
        for port in layer:
            mapped = project(port)
            neighbors = model.neighbors(port)
            if {project(x) for x in neighbors} != actual.neighbors(mapped):
                return False, len(seen)
            rooms = model.incident(port)
            if {project(x) for x in rooms} != set(actual.incident(mapped)):
                return False, len(seen)
            for room in rooms:
                controls, forbidden = model.controls(room)
                if (tuple(project(x) for x in controls), forbidden) != actual.controls(project(room)):
                    return False, len(seen)
            following.update(neighbors)
        seen.update(layer)
        layer = following - seen
    seen.update(layer)
    return len({project(x) for x in seen}) == len(seen), len(seen)


def check_joint_balls():
    rng = Random(51581)
    denominator = 2 * (2**61 - 1)
    stats = Counter()
    for side, width in ((12, 6), (384, 6), (6_000_000, 6), (6_000_000, 60)):
        for repeat in range(8):
            # Both halves of the printing are represented, independently of the fine offsets.
            point = (rng.randrange(denominator // 2) + (repeat % 2) * (denominator // 2),
                     rng.randrange(denominator))
            residue = rng.randrange(3), rng.randrange(3)
            symbolic = AffineTorus(point, denominator, residue)
            model = PortMap(symbolic)
            actual = PortMap(FiniteTorus(side))
            base = tuple(width * ((side * coord) // (width * denominator)) for coord in point)
            offsets = {(u, v) for u in (0, width - 3) for v in (0, width - 3)}
            fits = []
            for u, v in sorted(offsets):
                root = base[0] + residue[0] + u, base[1] + residue[1] + v
                ok, ports = selector_ball(symbolic, model, actual, root, 2)
                fits.append(ok)
                stats["ball tests"] += 1
                if ok:
                    stats["matched ports"] += ports
            if all(fits):
                stats["joint", side] += 1
            model.rooms.cache_clear()
            model.controls.cache_clear()
            model.incident.cache_clear()
    assert stats["joint", 6_000_000] == 16
    assert stats["joint", 12] < 8
    return stats


def literal_index(n, side, host, kind):
    i = host[0] * side + host[1]
    if kind == "selector":
        return 2 * n + i
    if kind == "reward":
        return 4 * n + i
    if kind == ("raw" if i < n else "gate"):
        return i
    raise ValueError((host, kind))


def clamped_stars(printed, ports, ids, symbolic, roots):
    """Return corresponding native microscopic addresses for two clamped selector neighborhoods."""
    side, n = ports.g.side, printed.n
    model = PortMap(symbolic)
    maps = [dict(), dict()]
    rooms = model.incident((symbolic.root, "selector"))
    expected = set()
    for room in rooms:
        controls, forbidden = model.controls(room)
        for which, root in enumerate(roots):
            local_room = address(symbolic, root, side, room)
            if local_room not in ids:
                return
            row_id = ids[local_room]
            row = printed.rows[row_id]
            mapped = tuple(literal_index(n, side, *address(symbolic, root, side, x))
                           for x in controls)
            if (mapped, forbidden) != (row.controls, row.forbidden) or row.probe:
                return
            store = maps[which]
            store.update(zip(controls, mapped))
            for offset in range(row.copies * (printed.spacer + 1)):
                key = room, offset
                store[key] = printed.starts[row_id] + offset
                expected.add(key)
    root_port = symbolic.root, "selector"
    for root, local in zip(roots, maps):
        if len(set(local.values())) != len(local):
            return
        cols = {ids[address(symbolic, root, side, room)] for room in rooms}
        if cols != set(printed.memberships[local[root_port]]):
            return
    if maps[0].keys() != maps[1].keys():
        return
    inverse = [{v: k for k, v in local.items()} for local in maps]
    for key in expected:
        for step in (-1, 1):
            adj = [printed.adjacent(local[key], step) for local in maps]
            if inverse[0].get(adj[0]) != inverse[1].get(adj[1]):
                return
            if any(min(local[key], neighbor) == printed.boolean_count and
                   abs(local[key] - neighbor) > 1 for local, neighbor in zip(maps, adj)):
                return
    return maps, [root_port, *sorted(expected)]


def check_native_histories():
    side = 36
    n = side**2 // 2
    printed = PrintedCycle(n, 1, 2, 2)
    actual = PortMap(FiniteTorus(side))
    rooms = [(h, label) for h in product(range(side), repeat=2) for label in actual.rooms(h)]
    assert len(rooms) == len(printed.rows)
    ids = {room: i for i, room in enumerate(rooms)}
    rng = Random(53817)
    cases = Counter()
    for rep in range(1600):
        tile = tuple(6 * rng.randrange(side // 6) for _ in range(2))
        offsets = [rng.randrange(3), rng.randrange(3)]
        root = tuple(t + s for t, s in zip(tile, offsets))
        other = (root[0] + 3, root[1]) if rep % 2 else (root[0], root[1] + 3)
        transpose = not (rep % 2)
        if selector(*root, transpose) == selector(*other, transpose):
            continue
        # Half turns and source roles are computed from the center of the common tile.
        symbolic = AffineTorus(tuple(2 * (t + 3) + 1 for t in tile), 2 * side, tuple(offsets))
        patch = clamped_stars(printed, actual, ids, symbolic, (root, other))
        if patch is None:
            continue
        maps, update_keys = patch
        states = [defaultdict(int), defaultdict(int)]
        if cases["pairs"] % 2:
            for key in maps[0]:
                value = rng.randrange(2 if maps[0][key] < printed.boolean_count else 3)
                for local, state in zip(maps, states):
                    state[local[key]] = value
        for k in range(240):
            key = update_keys[0] if k % 5 == 0 else rng.choice(update_keys[1:])
            weights = [printed.weights(local[key], state) for local, state in zip(maps, states)]
            assert weights[0] == weights[1]
            draw = rng.randrange(sum(weights[0]))
            bit = next(i for i in range(len(weights[0])) if draw < sum(weights[0][:i + 1]))
            for local, state in zip(maps, states):
                state[local[key]] = bit
            cases["exact microscopic updates"] += 1
            cases["selector updates"] += key == update_keys[0]
        cases["pairs"] += 1
        cases["raw half" if root[0] < side // 2 else "clause half"] += 1
        if cases["pairs"] == 32:
            break
    assert cases["pairs"] == 32 and min(cases["raw half"], cases["clause half"]) >= 4
    return cases


def recover_residues(side, width):
    """Broadcast from the probe along labeled shears. Each message carries just two residues."""
    finite = FiniteTorus(side)
    known = {(0, 0): (0, 0)}
    distances = {(0, 0): 0}
    queue = deque(known)
    edges = Counter()
    messages = 0
    while queue:
        h = queue.popleft()
        for move, reverse in product(range(4), (False, True)):
            neighbor = finite.shear(h, move, reverse)
            if neighbor == h:
                continue
            if not reverse:
                edges[h[0] * side + h[1], neighbor[0] * side + neighbor[1]] += 1
            axis, offset = divmod(move, 2)
            values = list(known[h])
            values[axis] = (values[axis] + (-1 if reverse else 1)
                            * (2 * values[1 - axis] + offset)) % width
            message = tuple(values)
            messages += 1
            if neighbor in known:
                assert message == known[neighbor]
                continue
            known[neighbor] = message
            distances[neighbor] = distances[h] + 1
            queue.append(neighbor)
    assert edges == Counter(mgg_edges(side))
    assert len(known) == side**2
    for h, value in known.items():
        assert value == tuple(x % width for x in h)
        if width % 6 == 0:
            assert all(selector(*h, t) == selector(*value, t) for t in (False, True))
    return messages, max(distances.values())


def check_native_forcing():
    """Use the actual rows to count private factors changed by rewriting a site."""
    side, copies, coupling = 12, 2, 3
    n = side**2 // 2
    printed = PrintedCycle(n, copies, coupling, 2)
    counts = Counter()
    for site in (*range(n), *range(2 * n, 4 * n)):
        rows = [printed.rows[j] for j in printed.memberships[site]]
        other = sorted({v for row in rows for v in row.controls if v != site})
        table = []
        for row in rows:
            mask = match = 0
            for v, bit in zip(row.controls, row.forbidden):
                if v != site:
                    pos = 1 << other.index(v)
                    mask |= pos
                    if bit:
                        match |= pos
            table.append((mask, match, row.copies))
        limit = copies * (13 if site < n else 8 * coupling + 7)
        for word in range(1 << len(other)):
            assert sum(k for mask, match, k in table if word & mask == match) <= limit
            counts["literal forcing bounds"] += 1
    # Retain loops in the quotient as agreeing incidences, prior to deleting physical loops.
    finite = FiniteTorus(6)
    for transposed in (False, True):
        stars = Counter()
        for root in product(range(6), repeat=2):
            bit = selector(*root, transposed)
            neighbors = (finite.shear(root, m, rev) for m, rev in product(range(4), (False, True)))
            same = sum(selector(*v, transposed) == bit for v in neighbors)
            stars[bit, same] += 1
        assert stars == {(0, 5): 4, (1, 7): 12, (1, 8): 20}
        counts["periodic stars"] += sum(stars.values())
    return counts


def check_rates():
    # With m=4(r+3) the variable spatial exponent stays strictly below 1/2.
    assert sum(Fraction(14)**i / factorial(i) for i in range(30)) > 10**6
    assert Fraction(1, 8) + Fraction(4 * 14, 256) < Fraction(1, 2)
    assert Fraction(19 * 3 * 300, 32768) < Fraction(3, 5)
    assert 1 - Fraction(38, 32768) > Fraction(99, 100) > 1 - Fraction(2, 100)


if __name__ == "__main__":
    print("Template floors and rational mixture bounds", check_floors(), flush=True)
    print("Finite and affine selector neighborhoods", dict(check_joint_balls()), flush=True)
    print("Paired literal native histories", dict(check_native_histories()), flush=True)
    print("Finite-energy certificates", dict(check_native_forcing()), flush=True)
    print("Labeled messages and maximum broadcast depths",
          [recover_residues(side, 6) for side in (12, 24, 36, 48, 60, 96)], flush=True)
    check_rates()
