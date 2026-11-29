"""Verify both seed codes, anonymous repairs, tensor witnesses and original SAT lifts."""

from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from full_support_on_regular_column_directions import echelon, products, syndrome
from projective_character_isolation import integer_det
from tensor_syndrome_words_with_full_schur_cube import (
    PRIME_COLUMNS, base_inverse, circuit_word, particular, projective, tensor_word,
    ternary_blocks, ternary_columns, ternary_word,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def seed_checks():
    ternary = ternary_columns()
    words = np.array(projective(6))
    table = words @ np.array(ternary).T % 3
    assert np.min(np.count_nonzero(table, axis=1)) == 30
    counts = 0
    for indices in combinations(range(len(PRIME_COLUMNS)), 4):
        assert integer_det([PRIME_COLUMNS[i] for i in indices]) % 1009
        counts += 1
    for columns, p, square in ((ternary,3,21), (PRIME_COLUMNS,1009,10)):
        r = len(columns[0])
        assert len(products(columns,r,2,p)) == square
        assert len(products(columns,r,3,p)) == len(columns)
        # Recover each physical unit vector with a literal homogeneous cubic.
        mons = list(combinations_with_replacement(range(r),3))
        convert = [tuple(prod(v[i] for i in term) % p for v in columns) for term in mons]
        for j in range(len(columns)):
            unit = tuple(int(k == j) for k in range(len(columns)))
            polynomial = particular(convert, unit, p)
            assert syndrome(convert, polynomial, len(columns), p) == unit
    return len(table), counts, len(PRIME_COLUMNS)**2 + len(ternary)**2


def scrambled(columns, prime, rng):
    array = np.array(columns, dtype=np.int64).T
    r = len(array)
    for _ in range(3*r):
        i,j = rng.sample(range(r),2)
        array[i] = (array[i] + rng.randrange(1,prime)*array[j]) % prime
    permutation = rng.sample(range(len(columns)),len(columns))
    array = array[:,permutation] * [rng.randrange(1,prime) for _ in columns] % prime
    return [tuple(map(int, row)) for row in array.T]


def anonymous_checks(rng):
    covers = preserved = shifted = 0
    for _ in range(3):
        for columns,p in ((ternary_columns(),3), (PRIME_COLUMNS,1009)):
            cols = scrambled(columns,p,rng)
            r = len(columns[0])
            if p == 3:
                blocks, covered = ternary_blocks(cols)
                assert len(covered) == len(cols)
                for block,table in blocks:
                    assert len(block) == 6 and len(table) == 27
                    for y in product(range(3),repeat=6):
                        local = [cols[j] for j in block]
                        s = syndrome(local,y,r,p)
                        assert all(table[s]) and syndrome(local,table[s],r,p) == s
                        preserved += 1
                covers += len(blocks)
            for _ in range(9):
                banned = [rng.randrange(p) for _ in cols]
                target = tuple(rng.randrange(p) for _ in range(r))
                offset = syndrome(cols,banned,r,p)
                residual = tuple((a-b) % p for a,b in zip(target,offset))
                z = ternary_word(cols,residual,blocks) if p == 3 else circuit_word(cols,residual,p)
                y = [(a+b) % p for a,b in zip(z,banned)]
                assert all(a != b for a,b in zip(y,banned)) and syndrome(cols,y,r,p) == target
                shifted += 1
    return covers, preserved, shifted


def tensor_checks(rng):
    full = coordinates = entries = 0
    for columns,p,d,s2,threshold in ((ternary_columns(),3,30,21,2),
                                      (PRIME_COLUMNS,1009,11,10,3)):
        m,r = len(columns),len(columns[0])
        for k in range(1,threshold+2):
            assert ((p-1)**(d**k) >= p**(2*r**k + s2**k + 2)) == (k >= threshold)
        assert (m < r*r) == (p == 1009)
        inverse = base_inverse(columns,p)
        # Use a materialized parity check independent of the axis multiplication used in the solver.
        base = np.array(columns, dtype=np.int64).T
        parity = base
        for k in range(1,threshold+1):
            if k > 1:
                parity = np.kron(parity,base) % p
            assert parity.shape == (r**k,m**k)
            for _ in range(3):
                b = np.array([rng.randrange(p) for _ in range(r**k)]).reshape((r,)*k)
                banned = np.array([rng.randrange(p) for _ in range(m**k)]).reshape((m,)*k)
                y = tensor_word(columns,p,b,banned,inverse)
                assert np.all(y != banned) and np.array_equal(parity @ y.flat % p, b.flatten())
                coordinates += m**k
                entries += parity.size
                full += 1
        # Direct cubic rank on a nontrivial square tensor, using only an independent row basis
        # of factorizable cubics. Its evaluation is the Kronecker square of the seed evaluation.
        base_cube = np.array(products(columns,r,3,p), dtype=np.int64)
        assert np.array_equal(base_cube,np.eye(m,dtype=np.int64))
        assert np.array_equal(np.kron(base_cube,base_cube),np.eye(m*m,dtype=np.int64))
    return full,coordinates,entries


def native_checks(rng):
    cols = ternary_columns()
    target = tuple(rng.randrange(3) for _ in range(6))
    banned = [rng.randrange(3) for _ in cols]
    shift = syndrome(cols,banned,6,3)
    blocks, _ = ternary_blocks(cols)
    z = ternary_word(cols,tuple((a-b) % 3 for a,b in zip(target,shift)),blocks)
    y = [(a+b) % 3 for a,b in zip(z,banned)]
    return native_ternary_word(cols, target, banned, y)


def native_ternary_word(cols, target, banned, y):
    # Two padding bits distinct from every field letter turn units and binaries into proper triples.
    clauses, values = [], [0,0]

    def group(value):
        start = len(values)+1
        sites = (start,start+1,start+2)
        values.extend(int(j == value) for j in range(3))
        clauses.append(sites)
        for i,j in combinations(sites,2):
            clauses.extend(((-i,-j,1),(-i,-j,-1)))
        return sites

    def force(literal):
        clauses.extend((literal,a,2*b) for a,b in product((1,-1),repeat=2))

    letters = [group(a) for a in y]
    for sites,beta in zip(letters,banned):
        force(-sites[beta])
    for row in range(len(target)):
        total = 0
        previous = group(0)
        force(previous[0])
        for i,col in enumerate(cols):
            c = col[row]
            if not c:
                continue
            total = (total + c*y[i]) % 3
            here = group(total)
            clauses.extend((-previous[a],-letters[i][b],here[(a+c*b) % 3])
                           for a,b in product(range(3),repeat=2))
            previous = here
        force(previous[target[row]])
    assert all(len({abs(x) for x in row}) == 3 for row in clauses)
    assert all(any(values[abs(x)-1] ^ (x < 0) for x in row) for row in clauses)
    raw = sum(value << i for i,value in enumerate(values))
    scored = 0
    for decor, anchor in product((False,True),range(2)):
        _, n, blocks = print_native(clauses,decor)
        bits = lift_word(clauses,raw,decor,anchor,False).to_bytes((n+7)//8,'little')
        def value(lit):
            byte, bit = divmod(abs(lit)-1,8)
            return (bits[byte] >> bit & 1) ^ (lit < 0)
        for block in blocks:
            assert all(any(value(lit) for lit in row) for row in block)
            scored += len(block)
    return len(clauses),scored


def shattering_controls(rng):
    # Test the cubic-evaluation lower bound on translated product cubes over F3.
    cell = [(1,a,b) for a,b in product((1,2),repeat=2)] + [(1,0,0),(1,0,1)]
    assert len(products(cell,3,3,3)) == 6
    assert len({syndrome(cell,y,3,3) for y in product((1,2),repeat=6)}) == 27
    planted = [v + (0,0,0) for v in cell] + [(0,0,0) + v for v in cell]
    planted.append((1,0,1,0,1,0))
    blocks, covered = ternary_blocks(planted)
    assert len(covered) == 12
    for t in product(range(3), repeat=6):
        y = ternary_word(planted,t,blocks)
        assert all(y) and syndrome(planted,y,6,3) == t
    trials = 0
    for n in range(1,7):
        cube = list(product(range(2),repeat=n))
        for _ in range(24):
            subset = rng.sample(cube,rng.randint(1,len(cube)))
            d = max(len(c) for k in range(n+1) for c in combinations(range(n),k)
                    if len({tuple(x[i] for i in c) for x in subset}) == 2**k)
            pairs = [rng.sample(range(3),2) for _ in range(n)]
            affine = [(1,)+tuple(tab[a] for a,tab in zip(v,pairs)) for v in subset]
            assert len(products(affine,n+1,3,3)) >= sum(comb(d,i) for i in range(min(d,3)+1))
            assert len(subset) <= sum(comb(n,i) for i in range(d+1))
            trials += 1
    return trials


if __name__ == "__main__":
    rng = Random(218305)
    print("Ternary dual lines, prime-field minors, cardinal cubic values:", seed_checks(), flush=True)
    print("Hidden six-site blocks, arbitrary local configurations, shifted witnesses:",
          anonymous_checks(rng), flush=True)
    print("Tensor words, complete coordinates, direct matrix entries:", tensor_checks(rng), flush=True)
    print("Proper source rows and two-anchor native row checks:", native_checks(rng), flush=True)
    print("Translated Boolean cube rank tests:", shattering_controls(rng))
