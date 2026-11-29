"""Finite transformation actions, input-dependent differences and actual one-hot gate rows."""

from cyclic_branched_link_homology import row_basis


def compose_maps(left, right):
    return tuple(left[i] for i in right)


def inverse(permutation):
    result = [0]*len(permutation)
    for i, j in enumerate(permutation):
        result[j] = i
    return tuple(result)


def generated_monoid(width, generators):
    identity = tuple(range(width))
    seen = {identity}
    queue = [identity]
    for word in queue:
        for g in generators:
            successor = compose_maps(g, word)
            if successor not in seen:
                seen.add(successor)
                queue.append(successor)
    return seen


def move_vector(transform, vector, prime):
    result = [0]*len(vector)
    for j, c in zip(transform, vector):
        result[j] = (result[j]+c) % prime
    return result


def difference(transform, vector, prime):
    return [(v-w) % prime for v, w in zip(move_vector(transform, vector, prime), vector)]


def action_filtration(width, discrepancies, prime, fixed=()):
    """If fixed moves are given, close each layer under their action (normal differences)."""
    space = [[int(i == j) for i in range(width)] for j in range(width)]
    dimensions = [width]
    while space:
        reduced = row_basis((difference(g, v, prime) for v in space for g in discrepancies), prime)
        while fixed and reduced:
            expanded = row_basis([*reduced, *(move_vector(g, v, prime)
                                              for v in reduced for g in fixed)], prime)
            if len(expanded) == len(reduced):
                break
            reduced = expanded
        dimensions.append(len(reduced))
        if len(reduced) == len(space):
            break
        assert len(reduced) < len(space)
        space = reduced
    return dimensions


def compile_state_bits(old_count, width, instructions, start=0):
    """A root bit per Boolean constant, followed by one ternary multiplexer per state bit."""
    gates = [((0,), 0), ((0,), 3)]
    root = tuple(old_count+int(j == start) for j in range(width))
    states = []
    mux = sum((pattern >> (1+(pattern & 1)) & 1) << pattern for pattern in range(8))
    for father, literal, zero, one in instructions:
        previous = root if father is None else states[father]
        sources = []
        for transform in (zero, one):
            if len(set(transform)) == 1:
                sources.append([old_count+int(j == transform[0]) for j in range(width)])
            else:
                assert set(transform) == set(range(width))
                sources.append([previous[i] for i in inverse(transform)])
        a, b = sources if literal > 0 else reversed(sources)
        current = []
        for on_zero, on_one in zip(a, b):
            current.append(old_count+len(gates))
            gates.append(((abs(literal)-1, on_zero, on_one), mux))
        states.append(tuple(current))
    return gates, states


def actual_states(old_bits, instructions, start=0):
    states = []
    for parent, lit, zero, one in instructions:
        side = old_bits[abs(lit)-1] ^ int(lit < 0)
        incoming = start if parent is None else states[parent]
        states.append((one if side else zero)[incoming])
    return states
