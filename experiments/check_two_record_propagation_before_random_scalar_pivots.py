"""Verify the extra conflicts for scalar elimination on the K4 and K5."""
from itertools import combinations, combinations_with_replacement, product

from check_interleaved_public_pivots_and_the_ternary_charge import Charge

from local_prime_equations_for_a_first_public_prism_pair import pins, reduce_rows
from normalized_cubic_slices_on_a_signed_three_sat_input import Program, Pseudo


def compatible(clauses, fixed, left, right):
    """The public two-record test. left and right are records of signed assignments."""
    assumed = dict(fixed)
    for a in (left, right):
        for i, x in a.items():
            if assumed.setdefault(i, x) != x:
                return None
    closure = reduce_rows(clauses, assumed)
    return None if closure is None else closure[0]


def check(tag):
    p = Program(tag)
    fixed = pins(p.rows)
    table = Pseudo(p, 1-tag)
    g = p.genuine([])
    heads = [a for a in table.names if a.get(1) == 0 and a.items() <= g.items()]
    for a in heads:
        assert compatible(p.rows, fixed, a, {}) == g
        for y in table.names:
            assert (compatible(p.rows, fixed, a, y) is not None) == (y.items() <= g.items())
    # Strengthen each pair of included labels to two complete vertex records.
    # K4 has no slack for this strengthened test. Two different owners fail.
    count = 0
    states = [s for group in table.states for s in group]
    for i, j in combinations_with_replacement(range(36), 2):
        joined = compatible(p.rows, fixed, states[i], states[j])
        assert joined is None or table.adj[i] & (1 << j)
        count += int(joined is not None)
    assert count == 36
    return len(heads), len(heads)*len(table.names), count


def k5():
    ch = Charge(5, 1)
    fixed = pins(ch.rows)
    edges = list(combinations(range(5), 2))
    trits = ch.trits[0]
    states = []
    for i in range(5):
        ports = [e for e in edges if i in e]
        for values in product(range(3), repeat=4):
            signed = [x if a == i else -x for x, (a, b) in zip(values, ports)]
            if sum(signed) % 3 != int(i == 0):
                continue
            z = {**fixed, ch.switch[0]: 1}
            def put(names, x):
                z.update({a: int(k == x % 3) for k, a in enumerate(names)})
            for e, x in zip(ports, values):
                put(trits[edges.index(e)], x)
            if i == 0:
                put(trits[10], values[0]-1)
            put(trits[11+i], sum(signed[:2])-int(i == 0))
            assert all(any(z[abs(l)] == int(l > 0) for l in row)
                       for row, v in zip(ch.rows, ch.where) if i == v)
            states.append(z)
    assert len(states) == 135
    count = 0
    for a, b in combinations_with_replacement(states, 2):
        result = compatible(ch.rows, fixed, a, b)
        match = all(a[v] == b[v] for v in a.keys() & b.keys())
        assert match == (result is not None)
        count += int(match)
    assert count == 135+10*27*9
    return count


if __name__ == "__main__":
    print("K5 compatible records, every two-state UCP retained", k5())
    for sign in (0, 1):
        print("mark, UCP heads, ordered checks, compatible full local records", sign, check(sign))
