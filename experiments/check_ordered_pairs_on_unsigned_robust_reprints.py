"""Binary relation calculations on the recovered physical modules; no chosen gate orientation."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_random_row_on_the_robust_parity_reprint import old_formula
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover
from robust_matching_repairs_on_four_row_lifts import clause_gate_blocks


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def compose(left, right):
    # Many representatives of the same gate or wire have exactly the same row.
    rows = {}
    for mask in set(left):
        value = 0
        for v in members(mask):
            value |= right[v]
        rows[mask] = value
    return tuple(rows[m] for m in left)


def transpose(r):
    result = [0]*len(r)
    for i, row in enumerate(r):
        for j in members(row):
            result[j] |= 1 << i
    return tuple(result)


def union(a,b):
    return tuple(x|y for x,y in zip(a,b))


def closure(r):
    r = tuple(row | (1 << i) for i,row in enumerate(r))
    while True:
        nxt = compose(r,r)
        if nxt == r:
            return r
        r = nxt


def diagonal(mask,n):
    return tuple(mask & (1<<i) for i in range(n))


def nonempty(r):
    return sum(1 << i for i,row in enumerate(r) if row)


def interpreted_incidence(wire, adjacent):
    n = len(wire)
    gate = closure(adjacent)
    opposite = tuple(g & ~(a | (1<<i)) for i,(g,a) in enumerate(zip(gate,adjacent)))
    out = nonempty(tuple(w&o for w,o in zip(wire,opposite)))
    most = max(w.bit_count() for w in wire)
    ref = sum(1<<i for i,w in enumerate(wire) if w.bit_count() == most)
    inp = ((1<<n)-1) & ~(ref|out)
    final = ref & out
    inputs = tuple(g & inp for g in gate)

    same_operand = sum(1<<i for i,(w,g) in enumerate(zip(wire,gate))
                       if (inp >> i) & 1 and (w & g & inp & ~(1<<i)))
    repeated_gate = nonempty(compose(gate,diagonal(same_operand,n)))
    out_not = out & repeated_gate & ~ref
    out_and = out & ~repeated_gate & ~ref
    old_wires = tuple(w if (w & (out|ref)) == 0 else 0 for w in wire)
    original = nonempty(old_wires)
    negative = tuple(w & original for w in wire)
    positive = compose(compose(tuple(w & out_not for w in wire),inputs),negative)
    first_product = compose(inputs,tuple(w & out_and for w in wire))
    arguments = union(inputs,compose(first_product,inputs))
    final_arguments = compose(diagonal(final,n),arguments)
    return final, original, compose(final_arguments,positive), compose(final_arguments,negative)


def opposite_decision(wire,old,positive,negative):
    sizes = {wire[i].bit_count() for i in members(old)}
    if len(sizes) != 2:
        raise ValueError("expected two old occurrence counts on the cover")
    low = sum(1<<i for i in members(old) if wire[i].bit_count() == min(sizes))
    p = tuple(m&low for m in positive)
    q = tuple(m&low for m in negative)
    pt, qt = transpose(p), transpose(q)
    odd = union(compose(pt,p),compose(qt,q))
    odd = tuple(row & ~name for row,name in zip(odd,wire))
    even = union(compose(pt,q),compose(qt,p))
    even = tuple((w | r) if low & (1<<i) else 0 for i,(w,r) in enumerate(zip(wire,even)))
    for _ in range((2*len(wire)).bit_length()):
        nxt_even = union(compose(even,even),compose(odd,odd))
        nxt_odd = union(compose(even,odd),compose(odd,even))
        if (nxt_even,nxt_odd) == (even,odd):
            break
        even,odd = nxt_even,nxt_odd
    return all(not row & (1<<i) for i,row in enumerate(odd))


def control(clauses, seed, expected=None):
    gates = [g for block in clause_gate_blocks(clauses) for g in block]
    labels = [w for x,y,z,_ in gates for w in (0,x,0,y,z,z)]
    n = len(labels)
    scramble = list(range(n))
    Random(seed).shuffle(scramble)
    by_wire = defaultdict(int)
    for m,w in enumerate(labels):
        by_wire[w] |= 1 << scramble[m]
    wire = [0]*n
    for m,w in enumerate(labels):
        wire[scramble[m]] = by_wire[w]
    graph = [0]*n
    for j in range(len(gates)):
        for a,b in product(range(2),repeat=2):
            edge = [scramble[6*j+i] for i in (a,2+b,4+(a^b))]
            mask = sum(1<<v for v in edge)
            for v in edge:
                graph[v] |= mask & ~(1<<v)
    final, original, p, q = interpreted_incidence(wire,graph)
    site_names = {abs(x) for c in clauses for x in c}
    assert original == sum(by_wire[x] for x in site_names)
    found = Counter()
    for i in members(final):
        pos = [x for x in site_names if p[i] & by_wire[x]]
        neg = [x for x in site_names if q[i] & by_wire[x]]
        assert p[i] == sum(by_wire[x] for x in pos) and q[i] == sum(by_wire[x] for x in neg)
        found[tuple(sorted(pos+[-x for x in neg]))] += 1
    assert found == Counter({c:2*v for c,v in Counter(tuple(sorted(c)) for c in clauses).items()})
    if expected is not None:
        assert opposite_decision(wire,original,p,q) == expected
    return n,final.bit_count()


if __name__ == '__main__':
    fixtures = [[tuple((-v if b else v) for v,b in zip((1,2,3),bits))]
                for bits in product(range(2),repeat=3)]
    fixtures.extend([old_formula(False), old_formula(True), [(1,-2,3)]*3+[(-1,2,-4)]])
    totals = [0,0]
    for seed,old in enumerate(fixtures):
        for extra in (0,101):
            for j,v in enumerate(control(old,seed+extra)):
                totals[j] += v
    print("Permuted module representatives and signed final-output representatives",totals,flush=True)
    for h in (2,4):
        for yes in (False,True):
            print("Two-sheet parity readout", h,yes,control(ordinary_cover(h,2,yes),41,yes),flush=True)
