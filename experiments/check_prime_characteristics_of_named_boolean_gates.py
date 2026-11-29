"""Exhaust integer and modular degree tests and replay gates on a signed native section."""

from collections import Counter
from itertools import product
from math import comb, gcd, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def coefficients(n, truth):
    entries = [(truth >> word) & 1 for word in range(1 << n)]
    for bit in range(n):
        stride = 1 << bit
        for start in range(0, len(entries), 2*stride):
            for x in range(start, start+stride):
                entries[x+stride] -= entries[x]
    return entries


def split_face(vary, base):
    assert not vary & base
    positive = negative = 0
    sub = vary
    while True:
        if (vary.bit_count()-sub.bit_count()) % 2:
            negative |= 1 << (base | sub)
        else:
            positive |= 1 << (base | sub)
        if not sub:
            return positive, negative
        sub = (sub-1) & vary


def difference(truth, face):
    positive, negative = face
    return (truth & positive).bit_count()-(truth & negative).bit_count()


MENUS = ((2,), (3,), (5,), (7,), (2,3), (2,5), (3,5), (2,3,5))


def all_four():
    n = 4
    faces = [[split_face(vary,base) for vary in range(1 << n) if vary.bit_count() == d+1
              for base in range(1 << n) if not base & vary] for d in (1,2,3)]
    histograms = [Counter() for _ in faces]
    for truth in range(1 << (1 << n)):
        coeff = coefficients(n,truth)
        for d, group in enumerate(faces, 1):
            high = gcd(*(c for mask,c in enumerate(coeff) if mask.bit_count() > d))
            face_gcd = gcd(*(difference(truth,face) for face in group))
            assert face_gcd == high and high <= 1 << d
            histograms[d-1][high] += 1
    counts = []
    for d, hist in enumerate(histograms, 1):
        assert sum(hist.values()) == 65536 and set(hist) == set(range((1 << d)+1))
        row = [hist[0]]
        for menu in MENUS:
            M = prod(menu)
            good = sum(count for g,count in hist.items() if all(g % p == 0 for p in menu))
            assert (good == hist[0]) == (M > 1 << d)
            row.append(good)
        counts.append(row)
    assert histograms[2] == {i: (2 if i else 1)*comb(16,8-i) for i in range(9)}
    return counts, sum(map(len, faces))*65536


def logic(n, function):
    return sum(int(bool(function(*((x >> i) & 1 for i in range(n))))) << x for x in range(1 << n))


MUX = logic(3, lambda low, high, select: high if select else low)


def mux_dag(n, truth):
    """Shannon expansions from raw names; every proper intermediate uses at most n-1 names."""
    gates = []
    saved = {}

    def address(bits, table):
        if (bits,table) in saved:
            return saved[bits,table]
        if bits == 1:
            gate = ((0,), table)
        else:
            half = 1 << (bits-1)
            low = address(bits-1, table & ((1 << half)-1))
            high = address(bits-1, table >> half)
            gate = ((low, high, bits-1), MUX)
        saved[bits,table] = n+len(gates)
        gates.append(gate)
        return saved[bits,table]

    assert address(n, truth) == n+len(gates)-1
    return gates


def full_gate_values(word, n, gates):
    values = [word >> i & 1 for i in range(n)]
    for parents, table in gates:
        addr = sum(values[j] << i for i,j in enumerate(parents))
        values.append(table >> addr & 1)
    return values


def verify_images(images, n, truth_tables):
    assert len(images) == len(truth_tables)
    for image, truth in zip(images,truth_tables):
        expected = {m:c for m,c in enumerate(coefficients(n,truth)) if c}
        assert image == expected


def verify_obstruction(result, n, d, truths, menu):
    bad = result.obstruction
    assert bad is not None and bad.prime in menu and bad.vary.bit_count() == d+1
    assert 0 <= bad.vary < 1 << n and 0 <= bad.base < 1 << n and not bad.base & bad.vary
    delta = difference(truths[bad.gate], split_face(bad.vary, bad.base))
    assert bad.difference == delta and delta % bad.prime


def named_truths(n, gates):
    columns = [0]*(n+len(gates))
    for w in range(1 << n):
        for j,x in enumerate(full_gate_values(w,n,gates)):
            columns[j] |= x << w
    return columns


def sharp_dags(audit):
    comparisons = gates_checked = 0
    rng = Random(322008)
    for d in range(1, 6):
        n = d+1
        for menu in MENUS:
            M = prod(menu)
            if M > 1 << d:
                continue
            for parity in (0,1):
                corners = [x for x in range(1 << n) if x.bit_count() % 2 == parity]
                for size in (M, M-1):
                    truth = sum(1 << x for x in rng.sample(corners,size))
                    gates = mux_dag(n,truth)
                    tables = named_truths(n,gates)
                    assert tables[-1] == truth
                    assert abs(coefficients(n,truth)[-1]) == size
                    assert all(coefficients(n,t)[-1] == 0 for t in tables[:-1])
                    result = audit(n,gates,d,menu)
                    assert not result.universal and result.integer_images is None
                    if size == M:
                        assert result.obstruction is None
                    else:
                        verify_obstruction(result,n,d,tables,menu)
                        assert result.obstruction.gate == len(tables)-1
                    gates_checked += len(gates)
                    comparisons += 1
    # Test an unrestricted menu on the whole truth tables of sample DAGs,
    # including captures that miss the origin and require fixing an outside bit.
    for truth in (0, 65535, 0x6996, 0x0100, 0x8888, 0xB006, 0xD711, 0x8000):
        n = 4
        gates = mux_dag(n,truth)
        tables = named_truths(n,gates)
        for d in (1,2,3,4):
            menu = (2,3,5)
            result = audit(n,gates,d,menu)
            assert result.universal
            ok = all(not any(c for m,c in enumerate(coefficients(n,t)) if m.bit_count()>d) for t in tables)
            assert ok == (result.obstruction is None)
            if ok:
                verify_images(result.integer_images,n,tables)
            else:
                verify_obstruction(result,n,d,tables,menu)
            gates_checked += len(gates)
            comparisons += 1
    # Every order-two witness for this gate pins the remaining factor to one.
    gates = [((0,1,2), 1 << 7)]
    result = audit(4,gates,1,(2,3))
    verify_obstruction(result,4,1,named_truths(4,gates),(2,3))
    assert result.obstruction.base
    return comparisons, gates_checked


def gcd_of_named_images(passing_modulus):
    poles = [w for w in range(16) if w.bit_count() % 2 == 0]
    gates = []
    for count in (6,4,3):
        gates.append(((0,1,2,3),sum(1 << w for w in poles[:count])))
    prefix = [passing_modulus(4,gates[:i],3) for i in range(4)]
    assert prefix == [0,6,2,1]
    rng = Random(88421)
    ncalls = 0
    for n in (2,3,4,5):
        for _ in range(48):
            gates = []
            for gate in range(8):
                fanin = rng.randrange(1,5)
                ports = tuple(rng.randrange(n+gate) for _ in range(fanin))
                gates.append((ports,rng.getrandbits(1 << fanin)))
            truths = named_truths(n,gates)
            for d in (1,2,3):
                expected = gcd(*(c for truth in truths for m,c in enumerate(coefficients(n,truth))
                                 if m.bit_count() > d))
                assert passing_modulus(n,gates,d) == expected
                ncalls += 1
    return prefix, ncalls


def sharp_modulus_changes(passing_modulus):
    xor = logic(2, lambda a,b: a ^ b)
    conjunction = logic(2, lambda a,b: a & b)
    tested = changes = 0
    for d in range(1, 9):
        n = d+1
        gates = []
        prefix_parity = [0]
        for i in range(1,n):
            gates.append(((prefix_parity[-1],i),xor))
            prefix_parity.append(n+len(gates)-1)
        suffix = d
        for j in reversed(range(d)):
            gates.append(((prefix_parity[j],suffix),conjunction))
            if j:
                gates.append(((j,suffix),conjunction))
                suffix = n+len(gates)-1
        # The full face gives the only coefficient above degree d on n=d+1.
        face = split_face((1 << n)-1,0)
        truths = named_truths(n,gates)
        observed = [passing_modulus(n,(),d)]
        assert observed == [0]
        for i,truth in enumerate(truths[n:],1):
            top = difference(truth,face)
            value = passing_modulus(n,gates[:i],d)
            assert value == gcd(observed[-1],top)
            observed.append(value)
        distinct = [v for i,v in enumerate(observed) if not i or v != observed[i-1]]
        assert distinct == [0] + [1 << j for j in reversed(range(d+1))]
        changes += len(distinct)-1
        tested += len(observed)
    return tested, changes


def shuffled_section(audit):
    rng = Random(291106)
    n = 6
    # Six signed clauses share the first two literal truths, in alternating
    # order. The second path node on each of these has the same raw OR image.
    chosen = [(1,-2,3),(-2,1,-3),(1,-2,4),(-2,1,-4),(1,-2,5),(-2,1,6)]
    rows = chosen + [(-3,2,6),(-1,-4,-5),(5,6,4),(2,-3,-1)]
    rng.shuffle(rows)
    sections = literal_entries = independent_gate_cases = excess = 0
    for decorated, anchor in product((False,True),(0,1)):
        _, sites, blocks = print_native(rows,decorated)
        perm = list(range(sites))
        rng.shuffle(perm)
        switch = [rng.randrange(2) for _ in perm]
        printed = []
        for block in blocks:
            for row in block:
                mapped = [(perm[abs(a)-1]+1)*(1 if (a > 0) ^ switch[abs(a)-1] else -1) for a in row]
                rng.shuffle(mapped)
                printed.append(mapped)
        rng.shuffle(printed)
        masks = literal_masks(printed)
        raw_masks = literal_masks(rows)
        physical_tables = [0]*sites
        for word in range(1 << n):
            before = lift_word(rows,word,decorated,anchor,False)
            bits = [((before >> j) & 1) ^ switch[j] for j in range(sites)]
            named = sum(bit << perm[j] for j,bit in enumerate(bits))
            assert loss(masks,named) == loss(raw_masks,word)
            for j,bit in enumerate(bits):
                physical_tables[perm[j]] |= bit << word
            literal_entries += len(printed)

        # Build each received name directly on its influencing raw inputs.
        gates = []
        for truth in physical_tables:
            support = [j for j in range(n) if any((truth >> w ^ truth >> (w ^ (1 << j))) & 1
                                                   for w in range(1 << n))]
            assert len(support) <= 2
            parents = support or [0]
            table = sum(((truth >> sum(((w >> i) & 1) << j for i,j in enumerate(parents))) & 1) << w
                        for w in range(1 << len(parents)))
            gates.append((tuple(parents), table))

        # Conjoin the six distinct native nodes, undoing the name switches
        # and anchor phases. On independent physical inputs this has degree six.
        per_port = 4 if decorated else 3
        targets = [n+1+i*(3*per_port+1)+per_port for i,row in enumerate(rows) if row in chosen]
        assert len(targets) == len(chosen)
        phases = [switch[j] ^ anchor for j in targets]
        native_gate = logic(len(targets),lambda *bits: all(x ^ b for x,b in zip(bits,phases)))
        assert abs(coefficients(len(targets),native_gate)[-1]) == 1
        independent_gate_cases += 1 << len(targets)
        first = targets[0]
        gates.append(((n+perm[first],),logic(1,lambda x: x ^ phases[0])))
        for j,phase in zip(targets[1:],phases[1:]):
            gates.append(((n+len(gates)-1,n+perm[j]),logic(2,lambda acc,x: acc & (x ^ phase))))
        truths = named_truths(n,gates)
        assert truths[n:n+sites] == physical_tables
        desired = logic(n,lambda x,y,*unused: x | (1-y))
        assert truths[-1] == desired
        menu = (2,3)
        result = audit(n,gates,2,menu)
        assert result.universal and result.obstruction is None
        verify_images(result.integer_images,n,truths)
        sections += len(result.integer_images)
        gates.append(((n+len(gates)-1,2),logic(2,lambda a,b: a & b)))
        truths = named_truths(n,gates)
        result = audit(n,gates,2,menu)
        verify_obstruction(result,n,2,truths,menu)
        assert result.obstruction.gate == len(truths)-1 and abs(result.obstruction.difference) == 1
        excess += 1
    return sections,literal_entries,independent_gate_cases,excess


if __name__ == "__main__":
    from prime_characteristics_of_named_boolean_gates import audit_gate_menu, passing_characteristic_modulus

    print("four-variable integer and menu counts; face tests", all_four(), flush=True)
    print("truth-table DAG audits and gates checked", sharp_dags(audit_gate_menu), flush=True)
    print("named high-coefficient gcds along one DAG and random DAG comparisons",
          gcd_of_named_images(passing_characteristic_modulus), flush=True)
    print("binary chain prefixes and strict modulus changes at caps 1 through 8",
          sharp_modulus_changes(passing_characteristic_modulus), flush=True)
    print("exact named images, shuffled row checks, independent native gate inputs, violating gates",
          shuffled_section(audit_gate_menu), flush=True)
