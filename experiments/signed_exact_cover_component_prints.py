"""Print signed exact-one panels as proper ordinary ternary clauses with named readouts."""

from collections import Counter, defaultdict

from pinned_gate_sign_cnf import zero_pad_rows


def packet(scope, degrees, flip=0):
    return [tuple(-v if mask >> j & 1 else v for j, v in enumerate(scope))
            for mask in range(1 << len(scope)) if (mask ^ flip).bit_count() not in degrees]


def mixed_print(rows):
    # The shared ports of genuine equality packets remain visible after binary clone contraction.
    fields, clauses, uses = [], [], defaultdict(list)
    for row in rows:
        ports = []
        for v in row:
            fields.append(abs(v))
            ports.append(len(fields))
            uses[abs(v)].append(len(fields))
        mask = sum(int(v < 0) << i for i, v in enumerate(row))
        clauses.extend(packet(tuple(ports), (1,), mask))
    cycles = []
    for v, ports in uses.items():
        if len(ports) >= 3:
            equal = tuple(range(len(fields)+1, len(fields)+4))
            fields.extend([v]*3)
            clauses.extend(packet(equal, (0, 3)))
            cycles.extend([e, *ports[j::3]] for j, e in enumerate(equal))
        elif len(ports) == 2:
            cycles.append(ports)
    start = len(fields)+1
    guards = sum(map(len, cycles))
    fields.extend([0]*(3*((guards+2)//3)))
    for j in range(start, len(fields)+1, 3):
        clauses.extend(zero_pad_rows((j, j+1, j+2)))
    for cycle in cycles:
        for i, v in enumerate(cycle):
            clauses.append((-v, cycle[(i+1) % len(cycle)], start))
            start += 1
    assert max(Counter(abs(v) for row in clauses for v in row).values()) <= 8
    return clauses, fields


def panelize(port_rows):
    """Three source literals occupy opposite positions from three new private variables."""
    last = max(abs(v) for row in port_rows for v in row)
    rows, private = [], []
    for ports in port_rows:
        inside = (last+1, last+2, last+3)
        last += 3
        ring = [v for pair in zip(inside, ports) for v in pair]
        rows.extend(tuple(ring[(j+t) % 6] for t in range(3)) for j in range(6))
        private.append(inside)
    return rows, private


def graph_ports(graph):
    edge_ids = {tuple(sorted(e)): i for i, e in enumerate(sorted(tuple(sorted(e)) for e in graph.edges), 1)}
    return [tuple(edge_ids[tuple(sorted((u, v)))] for v in sorted(graph[u])) for u in sorted(graph)]
