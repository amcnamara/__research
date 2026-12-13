"""Read canonical clause records and check the signed and rational tables.

For either sector, each of four arrays of q^3 states covers the triples
of blocks outside one omitted vertex. Check agreement on all intersections
and every label conflict. This verifies the cubic marginals without expanding
a tensor of length 1887^3.
"""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import or_, xor

from check_projected_sat_slices_at_full_degree_field_points import (
    Encoder, basis, bits,
)
from check_projections_of_unique_three_sat_syndromes import Program, active, qsize
from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from coprime_charges_on_the_protected_cubic_sat_syndrome import (
    Sectors, direction, ports,
)


def single():
    for tag in range(2):
        p = Program(tag)
        words = active(p)
        assert words[0][:2] == (0, tag) and len(p.labels()) == 899
        assert all((u, -p.real[0, 1][j], p.shift[(j-(u == -1)) % 3]) in p.rows
                   for j in range(3) for u in (1, -1))
        checked = 0
        for i in range(4):
            edges = ports(i)
            g = [p.shift if (i, e) == (0, (0, 1)) else p.real[e] for e in edges]
            for sym in g:
                assert sym in p.rows
                assert all((-a, -b, 3) in p.rows for a, b in combinations(sym, 2))
            for a in range(3):
                images = []
                for b in range(3):
                    legal = []
                    for c in range(3):
                        exclusion = (-g[0][a], -g[1][b], -g[2][c])
                        if exclusion not in p.rows:
                            legal.append(c)
                    c, = legal
                    assert sum(direction(i, e)*v for e, v in zip(edges, (a, b, c))) % 3 == 0
                    images.append(c)
                    checked += 1
                assert sorted(images) == [0, 1, 2]
        print("Single sign, pair transports, residual shift", tag, checked, (-1) % 3)


def elementary(p):
    for q in (0, 2, 3):
        for marker in range(2):
            count = sum(p.is_word(p.total(q, v, marker))
                        for v in product(range(max(1, q)), repeat=6))
            assert count == int(not q and marker == p.forced)
    # Independent check on the control wires, before restricting to one sector.
    for b, y, v, w in product(range(2), repeat=4):
        vals = {1:b, 2:y, 3:0, 4:0, 5:0, 6:v, 7:w}
        assert all(any(vals[abs(t)] == (t > 0) for t in clause) for clause in p.rows[:12]) == (
            v+w == b and bool(b or y == p.forced))
    assert all((1, 3, -d) in p.rows for d in p.free)


def joined(states):
    vals = {}
    for row in states:
        if any(vals[j] != row[j] for j in row.keys() & vals.keys()):
            return None
        vals.update(row)
    return vals


def worlds(p, q, tag, groups, names):
    # A label belongs to its variable's owner or its clause's owner.
    positions = p.owner[1:]+p.where
    packed = [sum(1 << j for s, g in zip(positions, groups) if s == i for j in g)
              for i in range(4)]
    assert sum(packed) == (1 << len(names))-1
    tables = p.local_choices(q, tag)
    sets = []
    for i, rows in enumerate(tables):
        local = [g for j, g in zip(positions, groups) if j == i]
        sets.append([])
        for row in rows:
            mask = 0
            for group in local:
                j, = [j for j in group if names[j].items() <= row.items()]
                mask |= 1 << j
            sets[i].append(mask)
    counts = []
    for omit in range(4):
        ids = [j for j in range(4) if j != omit]
        readers = []
        for v in product(range(q*q), repeat=3):
            ii = list(zip(ids, v))
            vals = joined([tables[i][r] for i, r in ii])
            if vals is None:
                continue
            # One and the same partial assignment produces every selected
            # label. This excludes all conflicting pairs at once.
            mask = reduce(or_, (sets[i][r] for i, r in ii))
            assert all(names[j].items() <= vals.items() for j in bits(mask))
            assert mask.bit_count() == sum(i != omit for i in positions)
            readers.append(mask)
        assert len(readers) == q**3
        counts.append(readers)
    for i, j in combinations(range(4), 2):
        both = ~(packed[i] | packed[j])
        assert Counter(h & both for h in counts[i]) == Counter(h & both for h in counts[j])
    for i in range(4):
        if i != 0:
            assert all((s >> 1 & 1) and (s >> (2+tag) & 1) for s in counts[i])
    return counts, packed


def test_counts(worlds2, worlds3):
    # Check the signed mass after merging coincident local assignments.
    # For each omission, retain actual selected records, not source IDs.
    sizes = []
    for x, y in zip(worlds2, worlds3):
        a, b = Counter(x), Counter(y)
        total = 0
        for z in a.keys() | b.keys():
            prob = 27*a[z]+8*b[z]    # denominator 432
            signed = 3*b[z]-10*a[z]
            assert prob > 0
            total += signed
        assert total == 1 and 27*sum(a.values())+8*sum(b.values()) == 432
        sizes.append(len(a.keys() | b.keys()))
    return sizes


def flips(p, names, groups, worlds, packed):
    # Verify the free-pair hypotheses directly on the q=3 sector with
    # the wrong y pin. Each d is fixed to zero in these initial worlds.
    mask = reduce(or_, (s for states in worlds for s in states))
    out = []
    for seg in p.segments:
        positions = []
        for d, clause in seg:
            var = groups[d-1]
            g = groups[p.n+clause]
            assert p.rows[clause] == (1, 3, -d)
            pair = [i for i in g if names[i][1] == 1 and names[i][3] == 0]
            four = tuple(var)+tuple(pair)
            assert pair == [g[3], g[4]]
            u = sum(1 << j for j in four)
            assert u & packed[0] == u
            for j in four:
                # All off-direction conflicts use impossible b or f values.
                for k in bits(mask & ~u):
                    assert all(names[j][z] == names[k][z] for z in names[j].keys() & names[k].keys())
                for words in worlds[1:]:
                    assert all((h >> j & 1) == (names[j][d] == 0) for h in words)
            positions.append(four)
        out.append(positions)
    return out

def address_test(field, positions):
    # The power display lists all input polynomial values on every orbit.
    # At z different from zero and one the free changes attain full rank
    # over the subfield. There is one dual copy per orbit conjugate.
    powers = field.powers
    by_point = Counter()
    exceptions = 0
    for t, (z, size) in enumerate(zip(map(int, field.z), map(int, field.sizes))):
        values = list(map(int, powers[:, t]))
        changes = [reduce(xor, (values[j] for j in row)) for row in positions]
        d = len(basis(changes))
        if z in (0, 1):
            assert not d and size == 1
            assert values[0] == 1
            assert all(v == z for v in values[1:])
            continue
        assert d == size == len(basis(values[:field.t]))
        by_point[d] += size
        exceptions += size*(field.q >> d)
    assert sum(by_point.values()) == field.q-2
    total = field.q**2
    rejected = field.q//2
    zero = field.q+exceptions
    changed = total-field.q*2-exceptions
    # At z=0 the nonzero probe hits label 0, unused by the wrong sector.
    assert zero+changed+rejected*2 == total
    print("Field rank census, zero, retracted, first bit, all ones",
          sorted(by_point.items()), zero, changed, field.q//2, rejected)
    return rejected


def main():
    single()
    field = None
    previous = None
    for sign in range(2):
        p = Sectors(sign)
        elementary(p)
        names = p.labels()
        groups, _ = gate_space(p.rows)
        assert len(groups) == p.n+len(p.rows) and len(groups) % 2 == 1
        w2, pos = worlds(p, 2, 1-sign, groups, names)
        w3, other = worlds(p, 3, 1-sign, groups, names)
        assert pos == other
        sizes = test_counts(w2, w3)
        dirs, = flips(p, names, groups, w3, pos)
        assert all(not v & 1 for rows in w3 for v in rows)
        assert len(dirs) == 4*p.half
        assert (p.n, len(p.rows), len(names)) == (114, 237, 1887)
        print("Sign, variables, clauses, labels, signed support sizes by omission, changes",
              sign, p.n, len(p.rows), len(names), sizes, len(dirs))
        if field is None:
            field = Encoder(len(names))
        else:
            assert previous == dirs
        assert field.q == qsize(len(names)) and field.t == p.half
        previous = dirs
        excluded = address_test(field, dirs)
        assert (field.q**2, excluded) == (68_719_476_736, 131_072)
        print("Total addresses, rejected, accepted, signed totals",
              field.q**2, excluded, field.q**2-excluded, (3*27, -10*8))


if __name__ == "__main__":
    main()
