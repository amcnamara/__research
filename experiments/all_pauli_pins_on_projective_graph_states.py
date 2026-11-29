"""Joint consistency of local Pauli eigenbras on a graph-state tensor over an odd prime."""

from functools import cache

from visible_sharing import kernel_basis


def adjacency(order, edges):
    graph = [0] * order
    for i, j in edges:
        if i == j or graph[i] >> j & 1:
            raise ValueError("expected a simple graph")
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return graph


@cache
def imaginary_unit(prime):
    if prime % 4 == 3:
        return None
    return next(i for i in range(2, prime) if i*i % prime == prime-1)


def eigenbra(prime, point):
    """Return the local Pauli axis and the sign of the row eigenvalue."""
    a, b = (x % prime for x in point)
    if prime == 2 or (a == 0 and b == 0):
        raise ValueError("expected a nonzero direction in odd characteristic")
    if a == 0 or b == 0:
        return "Z", -1 if a == 0 else 1
    if a == b:
        return "X", 1
    if (a+b) % prime == 0:
        return "X", -1
    unit = imaginary_unit(prime)
    if unit is not None:
        if (b-unit*a) % prime == 0:
            return "Y", -1
        if (b+unit*a) % prime == 0:
            return "Y", 1
    return None, 1


def stabilizer_support_and_sign(graph, centers):
    """Product of the generators at centers, in the local Hermitian Pauli convention."""
    odd = twice_induced_edges = 0
    remaining = centers
    while remaining:
        bit = remaining & -remaining
        neighbors = graph[bit.bit_length() - 1]
        odd ^= neighbors
        twice_induced_edges += (neighbors & centers).bit_count()
        remaining ^= bit
    twice_phase = twice_induced_edges + (centers & odd).bit_count()
    return centers | odd, -1 if (twice_phase // 2) % 2 else 1


def pauli_pins_pass(graph, pins):
    """Test the full signed stabilizer subgroup supported on the specified measurement axes."""
    equations = []
    negatives = 0
    for i, (axis, sign) in enumerate(pins):
        bit = 1 << i
        if sign < 0:
            negatives |= bit
        if axis is None:
            equations.extend((bit, graph[i]))
        elif axis == "X":
            equations.append(graph[i])
        elif axis == "Z":
            equations.append(bit)
        elif axis == "Y":
            equations.append(bit ^ graph[i])
        else:
            raise ValueError("unknown Pauli axis")
    for centers in kernel_basis(equations, len(graph)):
        support, stabilizer_sign = stabilizer_support_and_sign(graph, centers)
        observed_sign = -1 if (support & negatives).bit_count() % 2 else 1
        if observed_sign != stabilizer_sign:
            return False
    return True


def cubic_backbone(length):
    """Attach subdivided Petersen graphs by bridges to a path, filling every degree to three."""
    if length < 2:
        raise ValueError("use at least two backbone sites")
    edges = [(i, i+1) for i in range(length-1)]
    next_vertex = length
    for vertex in range(length):
        copies = 2 if vertex in (0, length-1) else 1
        for _ in range(copies):
            outer = list(range(next_vertex, next_vertex + 5))
            inner = list(range(next_vertex + 5, next_vertex + 10))
            port = next_vertex + 10
            edges.extend(((outer[0], port), (port, outer[1]), (port, vertex)))
            edges.extend((outer[i], outer[(i+1) % 5]) for i in range(1, 5))
            edges.extend((inner[i], inner[(i+2) % 5]) for i in range(5))
            edges.extend(zip(outer, inner))
            next_vertex += 11
    return adjacency(next_vertex, edges)
