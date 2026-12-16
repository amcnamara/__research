"""Audit which bypasses can be gathered by a depth-preserving OR tree.

Each bit of a Python integer is a truth table row. The circuit is a
topological list, with one record per wire for its own arrival time.
The tested approximation drops a child if the other one alone can be
true on a negative. "All" uses every such OR. "Reached" uses the ones
found before leaving the negative-supported part of the output cone.
"""

from heapq import heapify, heappop, heappush


def example(shared):
    gates = []

    def put(kind, *pins):
        gates.append((kind, pins))
        return len(gates) - 1

    common = {}

    def rising(d, start=0):
        if shared and (d, start) in common:
            return common[d, start]
        if d:
            a = rising(d - 1, start)
            b = rising(d - 1, start + (1 << (d - 1)))
            assert a != b
            k = put("&", a, b)
        else:
            k = put("b")
        common[d, start] = k
        return k

    def live(d):
        if not d:
            return put("a")
        return put("|", live(d - 1), dead(d - 1))

    def dead(d):
        if not d:
            return put("z")
        return put("&", live(d - 1), rising(d - 1))

    top = live(4)
    assert top == len(gates) - 1
    return gates


def best(arrivals):
    """Minimum OR delay including input arrivals, by two-smallest merging."""
    queue = list(arrivals)
    heapify(queue)
    while len(queue) > 1:
        a = heappop(queue)
        b = heappop(queue)
        heappush(queue, 1 + max(a, b))
    return queue[0]


def inspect(gates, share):
    leaves = [i for i, (_, pins) in enumerate(gates) if not pins]
    n = len(leaves)
    count = 1 << n
    full = (1 << count) - 1
    vals = {v: full // ((1 << (1 << i)) + 1) << (1 << i)
            for i, v in enumerate(leaves)}
    nrows = [sum(1 << i for i, v in enumerate(leaves) if gates[v][0] == k)
             for k in "ab"]
    neg = sum(1 << w for w in nrows)
    assert neg.bit_count() == 2

    def truth(op, a, b):
        return (a & b) if op == "&" else (a | b)

    depth, supported = {}, {}
    for v, (kind, pins) in enumerate(gates):
        if pins:
            a, b = pins
            vals[v] = truth(kind, vals[a], vals[b])
            depth[v] = max(depth[a], depth[b]) + 1
            supported[v] = truth(kind, supported[a], supported[b])
        else:
            depth[v] = 0
            supported[v] = vals[v]
        if not (vals[v] & neg):
            supported[v] = 0

    root = len(gates) - 1
    pos = vals[root] & ~vals[leaves[0]]
    assert pos and not (neg & pos or pos & supported[root])
    assert vals[root] & neg
    output_cone = {root}
    for v in reversed(range(len(gates))):
        if v in output_cone:
            output_cone.update(x for x in gates[v][1] if vals[x] & neg)

    for name in ("all", "reached"):
        new, arrival, jobs = {}, {}, []
        for v, (kind, pins) in enumerate(gates):
            if not pins:
                new[v], arrival[v] = vals[v], 0
                continue
            a, b = pins
            if kind == "|" and (name == "all" or v in output_cone):
                if not (new[a] & neg):
                    a, b = b, a
                if new[a] & neg and not (new[b] & neg):
                    jobs.append((arrival[b], new[b]))
                    new[v], arrival[v] = new[a], arrival[a]
                    continue
            new[v] = truth(kind, new[a], new[b])
            arrival[v] = 1 + max(arrival[a], arrival[b])
        assert new[root] == supported[root]
        cover, exclusive = 0, 0
        for _, bits in jobs:
            exclusive = (exclusive & ~bits) | (bits & ~cover)
            cover |= bits
        assert (cover & (pos | neg)) == pos
        delays = sorted(d for d, _ in jobs)
        private = [bool(exclusive & bits & pos) for _, bits in jobs]
        assert all(private)
        cost = sum(1 << d for d in delays)
        assert cost == {"all": 19, "reached": 15}[name]
        assert (1 << depth[root]) == 16
        print("shared", share, "inputs", n, "positive", pos.bit_count(),
              "policy", name, "arrivals", delays, "weight", cost,
              "delay", best(delays), "private", sum(private))


if __name__ == "__main__":
    for shared in (False, True):
        inspect(example(shared), shared)
