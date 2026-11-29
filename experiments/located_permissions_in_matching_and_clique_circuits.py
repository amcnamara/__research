"""Kleene circuits using stable location data and balanced colour obstructions."""

from functools import lru_cache
from itertools import combinations
from math import comb

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from kleene_matching_on_partial_permissions import augmenting_matcher


def substitute(circuit, program, inputs):
    source, output = program
    if source.inputs != len(inputs):
        raise ValueError("wrong number of substituted inputs")
    wires = list(inputs)
    for table, parents in source.gates:
        wires.append(circuit.gate(table, (wires[p] for p in parents)))
    return wires[output]


def flagged_endpoints(program):
    """Input order is all permissions followed by stable, exact unresolved flags."""
    n = program[0].inputs
    circuit = Circuit(2*n)
    lower, upper, marked = [], [], []
    for i in range(n):
        flag = n+i
        lower.append(circuit.gate(8, (i, circuit.gate(1, (flag,)))))
        upper.append(circuit.gate(14, (i, flag)))
        marked.append(circuit.gate(8, (i, flag)))
    low = substitute(circuit, program, lower)
    high = substitute(circuit, program, upper)
    unresolved = circuit.fold(14, marked, 0)
    return circuit, circuit.gate(14, (low, circuit.gate(8, (high, unresolved))))


def matching_block(n, rows, cols):
    """All possible unknowns lie in named rows times named columns."""
    rows, cols = tuple(rows), tuple(cols)
    if (len(set(rows)) != len(rows) or len(set(cols)) != len(cols)
            or any(not 0 <= i < n for i in (*rows, *cols))):
        raise ValueError("invalid block coordinates")
    circuit = Circuit(n*n)
    zero, one = circuit.gate(0, ()), circuit.gate(1, ())
    match = lru_cache(maxsize=None)(augmenting_matcher)

    @lru_cache(maxsize=None)
    def inside(left, right):
        if not left:
            return one
        i, *rest = left
        return circuit.fold(14, (
            circuit.gate(8, (n*i+j, inside(tuple(rest), right[:u]+right[u+1:])))
            for u,j in enumerate(right)), 0)

    terms = []
    for size in range(min(len(rows),len(cols))+1):
        for left in combinations(rows,size):
            for right in combinations(cols,size):
                remaining = [zero if i in rows and j in cols else n*i+j
                             for i in range(n) if i not in left
                             for j in range(n) if j not in right]
                outside = substitute(circuit, match(n-size), remaining) if remaining else one
                terms.append(circuit.gate(8, (outside,inside(left,right))))
    return circuit, circuit.fold(14, terms, 0)


def installed_matching(n, pairs):
    """Directed reachability after deleting d-1 arbitrary vertices, endpoints included."""
    pairs = tuple(pairs)
    left = {i for i,_ in pairs}
    right = {j for _,j in pairs}
    if (len(left) != len(pairs) or len(right) != len(pairs)
            or any(not 0 <= i < n for i in left | right)):
        raise ValueError("expected a matching")
    circuit = Circuit(n*n)
    zero, one = circuit.gate(0, ()), circuit.gate(1, ())
    deficit = n-len(pairs)
    if not deficit:
        return circuit, one
    reverse = dict(pairs)
    tests = []
    for removed in combinations(range(2*n), deficit-1):
        live = set(range(2*n))-set(removed)
        accessible = [one if i in live and i not in left else zero for i in range(n)] + [zero]*n
        for _ in range(2*n-1):
            following = accessible[:]
            for i in left & live:
                j = n+reverse[i]
                if j in live:
                    following[i] = circuit.gate(14, (accessible[i],accessible[j]))
            for j in range(n):
                if n+j in live:
                    paths = (circuit.gate(8, (accessible[i],n*i+j))
                             for i in range(n) if i in live)
                    following[n+j] = circuit.gate(14, (accessible[n+j], circuit.fold(14,paths,0)))
            accessible = following
        tests.append(circuit.fold(14, (accessible[n+j] for j in range(n) if j not in right), 0))
    return circuit, circuit.fold(8, tests, 1)


def clique_block(n, target, active, program):
    """Use the ordinary target-clique decision program only on stable extension graphs."""
    active = tuple(active)
    if len(set(active)) != len(active) or not set(active) <= set(range(n)):
        raise ValueError("invalid clique block")
    edges = tuple(combinations(range(n),2))
    index = {e:i for i,e in enumerate(edges)}
    circuit = Circuit(len(edges))
    zero, one = circuit.gate(0,()), circuit.gate(1,())
    if target <= 1:
        return circuit, one
    exterior = set(range(n))-set(active)
    terms = []
    for size in range(min(target,len(active))+1):
        for choice in combinations(active,size):
            chosen = set(choice)
            eligible = {v:circuit.fold(8, (index[tuple(sorted((v,u)))] for u in choice),1)
                        for v in exterior}
            stable = []
            for a,b in edges:
                if a in chosen and b in chosen:
                    stable.append(one)
                elif a in exterior and b in exterior:
                    stable.append(circuit.fold(8, (eligible[a],eligible[b],index[a,b]),1))
                elif a in chosen and b in exterior:
                    stable.append(eligible[b])
                elif b in chosen and a in exterior:
                    stable.append(eligible[a])
                else:
                    stable.append(zero)
            possible = substitute(circuit, program, stable)
            present = circuit.fold(8, (index[e] for e in edges if set(e) <= chosen),1)
            terms.append(circuit.gate(8, (possible,present)))
    return circuit, circuit.fold(14,terms,0)


def split_colours(colours, c):
    """Embed every c-colouring into 2c-1 equal parts after adding isolated vertices."""
    if not colours or c < 1 or any(not 0 <= a < c for a in colours):
        raise ValueError("invalid colouring")
    b = (len(colours)+c-1)//c
    parts = []
    for colour in range(c):
        vertices = [i for i,x in enumerate(colours) if x == colour]
        parts.extend(vertices[j:j+b] for j in range(0,len(vertices),b))
    assert len(parts) <= 2*c-1
    parts.extend([] for _ in range(2*c-1-len(parts)))
    filler = iter(range(len(colours),(2*c-1)*b))
    for part in parts:
        part.extend(next(filler) for _ in range(b-len(part)))
    return parts


def clique_orbit_boxes(n, parts):
    """Balanced rejecting box and equal-histogram calibrations on a half-clique host."""
    k = len(parts)+1
    b = len(parts[0])
    m = b*(k-1)
    if (not b or any(len(p) != b for p in parts)
            or sorted(v for p in parts for v in p) != list(range(m))):
        raise ValueError("expected a balanced partition of the core")
    h = n//2
    join_end = m+h-k
    if n % 2 or k < 3 or h < k or join_end > n:
        raise ValueError("cannot embed this core")
    group = {v:j for j,p in enumerate(parts) for v in p}
    edges = tuple(combinations(range(n),2))
    index = {e:i for i,e in enumerate(edges)}
    base = bytearray(int(a < join_end and m <= b1 < join_end) for a,b1 in edges)
    halfway = (n+join_end)//2
    reserve = [index[a,b1] for a in range(join_end,halfway) for b1 in range(halfway,n)]
    w = comb(k,2)
    t = comb(k-1,2)*b*b
    if t < w or len(reserve) < t+w:
        raise ValueError("reservations cannot realize the common histogram")
    for i in reserve[:w]:
        base[i] = 1
    box = base[:]
    for a,b1 in combinations(range(m),2):
        if group[a] != group[b1]:
            box[index[a,b1]] = 2

    def calibration(witness=()):
        candidate = base[:]
        if witness:
            if len(set(witness)) != k or not set(witness) <= set(range(m)):
                raise ValueError("expected k distinct core vertices")
            for e in combinations(sorted(witness),2):
                candidate[index[e]] = 1
            marked = reserve[:t]
        else:
            marked = reserve[w:w+t]
        for i in marked:
            candidate[i] = 2
        return candidate

    return box, calibration
