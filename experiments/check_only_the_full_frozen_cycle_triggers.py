"""Proper signed projections on executions with one shared odd check.

The tape scans use binary tags for program names, reduced exterior
padding, small tori, and independent size parameters. No full simulation
of all time steps of a universal machine or of a proof prover is used.
"""

from random import Random

from check_padded_clock_diagonals import enc, integer, parse, read_int, take
from check_selecting_a_member_on_the_frozen_column import (
    F, G, HEADER, big, failure, network, payload, reached,
)


def code(n, u):
    """XOR with the cyclic next bit, including the wrap."""
    return u ^ ((u >> 1) | ((u & 1) << (n - 1)))


def segments(n, pins):
    indexes = [j for j in range(n) if pins >> j & 1] or [0]
    after = indexes[1:] + [indexes[0] + n]
    return tuple(sum(1 << (i % n) for i in range(a, b)) for a, b in zip(indexes, after))


def extend(n, parts, support, target):
    """Complete target on support, setting the initial bit of each part to zero."""
    result = target
    for part in parts:
        if (result & part).bit_count() % 2:
            free = part & ~support
            if not free:
                return None
            result |= free & -free
    start = next((i for i in range(n) if
                  parts[0] >> i & 1 and not (parts[0] >> ((i - 1) % n) & 1)), 0)
    u = 0
    for i in range(n - 1):
        j = (start + i) % n
        u |= (((u ^ result) >> j) & 1) << ((j + 1) % n)
    assert code(n, u) == result and result & support == target
    return u


def projections():
    count = accepts = misses = separated = 0
    for n in range(2, 9):
        for pins in range(1 << n):
            parts = segments(n, pins)
            # Compute all actual private outputs independently first.
            images = {code(n, u) for u in range(1 << n) if not u & pins}
            assert len(images) == 1 << (n - max(1, pins.bit_count()))
            least = n + 1
            for support in range(1 << n):
                allowed = {a & support for a in images}
                full = not any((support & p) == p for p in parts)
                assert full == (len(allowed) == 1 << support.bit_count())
                if not full:
                    least = min(least, support.bit_count())
                x = support
                while True:
                    u = extend(n, parts, support, x)
                    assert (u is not None) == (x in allowed)
                    if u is not None and u & pins and pins.bit_count() == 1:
                        # For one pin a whole-cycle translation puts zero there.
                        u ^= (1 << n) - 1
                        assert code(n, u) & support == x
                    assert u is None or not u & pins
                    count += 1
                    accepts += int(u is not None)
                    misses += int(u is None)
                    if not x:
                        break
                    x = (x - 1) & support
            segment = min(parts, key=int.bit_count)
            assert least == segment.bit_count()
            odd = segment & -segment
            assert all((v & segment) != odd for v in images)
            separated += 1
        # If the extra wrap position can vary independently, every
        # pattern, including the previously excluded singleton, returns.
        assert {u ^ (u >> 1) for u in range(1 << n)} == set(range(1 << n))
    print("pin configurations", separated, "patterns", count,
          "realized", accepts, "excluded", misses)


def outer(raw):
    return HEADER + "0" * (len(raw)**2 - len(HEADER) - len(raw)) + raw


def main_input(n, j, u, side, rho, m, independent=None):
    assert 0 <= j < n and len(u) == n
    last = u[0] if independent is None else independent
    z = ("0" + "1" * n + "0" + "0" * j + "1" + "0" * (n-j-1)
         + u + last + integer(side) + enc(rho) + enc(rho) + integer(m) + enc(G))
    return outer(payload(G, z, m))


def physical(word):
    """Rewind the private marks while the input waits, then read the control bits."""
    h, k, body = parse(word)
    assert h == HEADER and k == 3
    _, tail = take(body.lstrip("0"))
    z, unused = take(tail)
    assert set(unused) == {"1"}
    if z[0] == "1":
        return 1, None, None
    n = z.index("0", 1) - 1
    selector = z[n+2:2*n+2]
    controls = z[2*n+2:3*n+3]
    saved = acc = 0
    for i, bit in enumerate(controls):
        if i:
            acc ^= (saved ^ int(bit)) & int(selector[i-1])
        saved = int(bit)
    side, data = read_int(z[3*n+3:])
    edges, data = take(data)
    extra, data = take(data)
    assert extra == edges
    # Real outcome and the single possible transition defect when we
    # override the failure and run every lane to the common success gate.
    bad = failure(network(side), int(edges[::-1], 2))
    return acc & int(not bad), acc, tuple(bad)


def tapes():
    n, side, m = 5, 3, 896
    adj = network(side)
    runs = lower = 0
    for bad, path in reached(adj, 0, 0).items():
        rho = format(path, "081b")[::-1]
        for u in ("00000", "00110", "01111", "11111"):
            asked = [physical(main_input(n, j, u, side, rho, m)) for j in range(n)]
            runs += n
            assert all(a == 0 and d == (bad,) for a, _, d in asked)
            assert sum(b << j for j, (_, b, _) in enumerate(asked)) == code(n, int(u[::-1], 2))
            # A proper and a complete offer get the very same physical
            # positive answer. Only the latter offers a valid proof.
            for kind in ("0", "1"):
                v = outer(payload(F, "1" + kind + integer(m) + enc(G), 128))
                assert physical(v) == (1, None, None)
                lower += 1
        opened = [physical(main_input(n, j, "01111", side, rho, m, "1")) for j in range(n)]
        assert [b for _, b, _ in opened] == [1, 0, 0, 0, 0]
    print("main", runs, "short", lower, "broken wrap", len(adj))


def overlap():
    rng = Random(161223)
    side = 9
    adj = network(side)
    base = reached(adj, 0, 0)
    moves = 0
    n = 4096
    parts = segments(n, 1)
    for i in range(128):
        # A single hole at any index suffices for the all-but-one offer.
        support = ((1 << n)-1) ^ (1 << rng.randrange(n))
        u = extend(n, parts, support, support & rng.getrandbits(n))
        assert u is not None and u & 1 == 0
        # Each of four lines inspects a gate in a different lane.
        lanes = rng.sample(range(n), 4)
        vertices = rng.sample(range(len(adj)), 4)
        seen = 0
        for v in vertices[:2]:
            seen |= sum(1 << e for e, _ in adj[v])
        bigger = seen
        for v in vertices[2:]:
            bigger |= sum(1 << e for e, _ in adj[v])
        assert 2 * bigger.bit_count() < side**2
        assert vertices[-1] in big(adj, seen)
        dest = min(big(adj, bigger))
        before = base[vertices[-1]]
        after = before ^ reached(adj, seen, vertices[-1])[dest]
        assert (before ^ after) & seen == 0 and failure(adj, after) == [dest]
        assert dest not in vertices
        assert all((code(n, u) >> j & 1) == (((u >> j) ^ (u >> ((j+1) % n))) & 1)
                   for j in lanes)
        moves += 1
    print("four-lane extensions", moves, "cycle length", n)


if __name__ == "__main__":
    projections()
    tapes()
    overlap()
