"""A bounded deterministic augmenting-path circuit and its two possible Boolean values."""

from itertools import combinations

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit


def augmenting_matcher(n, *, return_witness=False):
    """Unroll breadth-first augmentation; optionally expose its row-major matching wires."""
    if n < 1:
        raise ValueError("expected positive side")
    c = Circuit(n*n)
    zero = c.gate(0, ())
    one = c.gate(1, ())

    def neg(a):
        if a == zero:
            return one
        if a == one:
            return zero
        return c.gate(1, (a,))

    def both(a, b):
        if zero in (a,b):
            return zero
        if a == one or a == b:
            return b
        if b == one:
            return a
        return c.gate(8, (a,b))

    def either(a, b):
        if one in (a,b):
            return one
        if a == zero or a == b:
            return b
        if b == zero:
            return a
        return c.gate(14, (a,b))

    def any_gate(values):
        out = zero
        for value in values:
            out = either(out, value)
        return out

    def first(values):
        prior = zero
        answer = []
        for value in values:
            answer.append(both(value, neg(prior)))
            prior = either(prior, value)
        return answer

    match = [zero] * (n*n)
    for source in range(n):
        arcs = [(i, n+j, n*i+j) for i in range(n) for j in range(n)]
        arcs.extend((n+j, i, match[n*i+j]) for i in range(n) for j in range(n))
        incoming = [[] for _ in range(2*n)]
        outgoing = [[] for _ in range(2*n)]
        for edge, (a,b,_) in enumerate(arcs):
            incoming[b].append(edge)
            outgoing[a].append(edge)
        reached = [one if i == source else zero for i in range(2*n)]
        parent = [zero] * len(arcs)
        for _ in range(2*n-1):
            after = reached[:]
            for b, neighbors in enumerate(incoming):
                candidates = [both(reached[arcs[e][0]], arcs[e][2]) for e in neighbors]
                for edge, flag in zip(neighbors, first(candidates)):
                    parent[edge] = either(parent[edge], both(neg(reached[b]), flag))
                after[b] = either(reached[b], any_gate(candidates))
            reached = after
        free = [neg(any_gate(match[n*i+j] for i in range(n))) for j in range(n)]
        targets = first([both(reached[n+j], free[j]) for j in range(n)])
        path = [zero]*n + targets
        for _ in range(2*n-1):
            path = [either(path[a], any_gate(both(parent[e], path[arcs[e][1]]) for e in outgoing[a]))
                    for a in range(2*n)]
        take = [both(parent[e], path[b]) for e,(_,b,_) in enumerate(arcs)]
        match = [either(take[e], both(match[e], neg(take[n*n+e]))) for e in range(n*n)]
    if return_witness:
        return c, tuple(match)
    output = one
    for i in range(n):
        output = both(output, any_gate(match[n*i:n*(i+1)]))
    return c, output


def possible_values(circuit, inputs, universe):
    """Packed sets of boxes allowing zero and one, with shared wires kept intact."""
    values = list(inputs)
    for table, parents in circuit.gates:
        if not parents and table in (0,1):
            values.append((0,universe) if table else (universe,0))
        elif len(parents) == 1 and table == 1:
            a,b = values[parents[0]]
            values.append((b,a))
        elif len(parents) == 2 and table in (8,14):
            a,b = values[parents[0]]
            c,d = values[parents[1]]
            values.append((a|c,b&d) if table == 8 else (a&c,b|d))
        else:
            raise ValueError("expected AND, OR, NOT or a constant")
    return values


def balanced_hall_boards(r, side):
    """A single histogram on the Hall orbit, one zero control, and permutation controls."""
    ell = 2*r-1
    count = ell*ell-r*r
    if r < 2 or side <= ell:
        raise ValueError("need a nontrivial padded Hall block")
    upper = [side*i+j for i,j in combinations(range(ell,side),2)]
    if len(upper) < count+ell:
        raise ValueError("not enough strictly upper triangular slots")
    base = bytearray(side*side)
    for i in range(ell,side):
        base[side*i+i] = 1
    for j in upper[:ell]:
        base[j] = 1
    zeros = upper[ell:ell+count]

    def hole(rows, cols):
        result = base[:]
        for i in range(ell):
            for j in range(ell):
                if i not in rows or j not in cols:
                    result[side*i+j] = 2
        return result

    def calibration(permutation=None):
        result = base[:]
        if permutation is None:
            uncertain = zeros
        else:
            if sorted(permutation) != list(range(ell)):
                raise ValueError("invalid active permutation")
            for i,j in enumerate(permutation):
                result[side*i+j] = 1
            uncertain = upper[:ell] + zeros[:count-ell]
        for i in uncertain:
            result[i] = 2
        return result

    return hole, calibration
