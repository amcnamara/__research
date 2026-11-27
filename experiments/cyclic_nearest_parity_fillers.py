"""Code distance, cubic differences and exact cyclic SAT projections."""

from itertools import product

from compiling_sat_to_cyclic_clause_tables import A, D, compile_table, projected_gadget


def distance_control(p):
    # Fix the two free constant gauges, so each table occurs once.
    strings = list(product((0, 1), repeat=p))
    minimum = p*p
    tables = 0
    for a, b, c in product(strings[0:1 << (p-1)], strings[0:1 << (p-1)], strings):
        weight = sum(a[i] ^ b[j] ^ c[(i+j) % p] for i, j in product(range(p), repeat=2))
        if weight:
            minimum = min(minimum, weight)
        else:
            assert not any(a+b+c)
        tables += 1
    assert p-1 <= minimum <= p
    return tables, minimum


def derivative_control(p):
    count = 0
    for x, r, s, t in product(range(p), repeat=4):
        cube = ((x+r+s+t)**3 - (x+r+s)**3 - (x+r+t)**3 - (x+s+t)**3
                + (x+r)**3 + (x+s)**3 + (x+t)**3 - x**3)
        assert (cube - 6*r*s*t) % p == 0
        count += 1
    # The additive-character sum is rational after averaging over t.
    nonzero_monomials = sum(r*s % p != 0 for r, s in product(range(p), repeat=2))
    assert p*p - nonzero_monomials == 2*p-1
    return count


def compiled_control(chosen, expected):
    full, gadgets = compile_table(chosen)
    active = [set(A), set(), set()]
    for _, _, ports, _ in gadgets:
        for part, site in ports:
            active[1 if part == 'B' else 2].add(site)
    odd_corners = (1, 2, 4, 7)
    for i, j in product(range(D), repeat=2):
        if all(site not in layer for site, layer in zip((i, j, (i+j) % D), active)):
            interval = 4 * pow(i+2*j, 3, D) // D
            full[i*D+j] = odd_corners[interval]
    errors = sum(f.bit_count() % 2 == 0 for f in full)
    assert 2*errors < D-1
    decoders = [projected_gadget(full, *gadget) for gadget in gadgets]
    optimum = len(gadgets)
    for raw in range(1 << len(A)):
        a, b, c = ([0]*D for _ in range(3))
        for v, idx in enumerate(A):
            a[idx] = (raw >> v) & 1
        original = 0
        for ((scope, forbidden, ports, _), decoder) in zip(gadgets, decoders):
            bits = sum(((raw >> v) & 1) << k for k, v in enumerate(scope))
            original += bits == forbidden
            _, private = decoder[bits]
            for k, (part, idx) in enumerate(ports):
                (b if part == 'B' else c)[idx] = (private >> k) & 1
        attained = sum((a[i] + 2*b[j] + 4*c[(i+j) % D]) == full[i*D+j]
                       for i, j in product(range(D), repeat=2))
        assert original == attained
        optimum = min(optimum, attained)
    assert optimum == expected
    return errors, optimum


if __name__ == '__main__':
    print('Distinct parity tables and minimum nonzero weight:',
          [(p, *distance_control(p)) for p in (3, 5)])
    print('Cubic difference identities:', sum(map(derivative_control, (5, 7, 11))))
    print('Known parity optimum and projected SAT optimum at order 193:',
          [compiled_control(range(9), 1), compiled_control(tuple(range(7))+(8,), 0)])
