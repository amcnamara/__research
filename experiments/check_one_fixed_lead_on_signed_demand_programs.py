"""Independent signed replay of the number and output of an unmarked public pair reader."""
from one_fixed_lead_of_a_canonical_public_pair import Panel, observe, single_row, printed_field, entry
from compressed_public_address_on_a_verified_sat_assignment import Selector
from math import comb, factorial
from random import Random
from itertools import product

from a_first_public_pair_by_completing_an_unmarked_demand_sum import Unmarked, public, addresses
from two_injections_for_growing_cubic_charge_demands import Injections
from shared_demand_sites_in_two_cubic_charge_graphs import Demands


def relabel(program, pin=0):
    # Put the copy, dummy and active positions in deliberately different lexical roles.
    seed = Random(7710+pin)
    dummy = program.frees[0][0][0]
    heads = [dummy, 6, program.last, 2, 1] if pin == 0 else [program.last, 1, 2, dummy, 6]
    tail = [i for i in range(1, program.n+1) if i not in heads]
    seed.shuffle(tail)
    mapping = {i: (-j if seed.getrandbits(1) else j) for j, i in enumerate(heads+tail, 1)}
    for v, flip in [(6, 1), (1, 0), (2, 1), (dummy, 1), (program.last, pin)]:
        mapping[v] = abs(mapping[v])*(-1 if flip else 1)
    out = []
    for row in reversed(program.rows):
        signed = [mapping[abs(i)]*(1 if i > 0 else -1) for i in row]
        seed.shuffle(signed)
        out.append(tuple(signed))
    return tuple(out), mapping


def reverse(program, mapping, word):
    old = {i: word[abs(x)] ^ int(x < 0) for i, x in mapping.items()}
    assert all(any(old[abs(x)] == int(x > 0) for x in row) for row in program.rows)
    assert old[1] == old[2] and old[program.last] == program.k
    return old


def audit(n, k):
    p = Injections(k) if n == 43 else Demands(k, spread=(14 if n == 14 else None))
    rows, mapping = relabel(p, k)
    probe = Unmarked(rows)
    assert probe.marker == abs(mapping[1]) and probe.offset == abs(mapping[p.last])
    assert len(probe.dummy) == sum(len(group) for group in p.frees)
    h2 = len(p.adj)//2
    cost = (15**(h2+1)) << len(probe.dummy)
    assert cost == probe.multiplicity
    expected = {13: 1, 14: 15 if k else 2, 43: factorial(43)//factorial(13)}[n]
    print(n, k, len(rows), len(probe.sites), probe.count//cost, probe.sectors, probe.nullity)
    assert probe.count == cost*expected
    for pos in [0, 1, probe.count//2, probe.count-1]:
        w = probe.unrank(pos)
        old = reverse(p, mapping, w)
        assert invert(probe, w) == pos
    assert probe.unrank(-1) is probe.unrank(probe.count) is None
    altered(p, mapping, rows)
    return p, mapping, rows, probe


def invert(probe, word):
    # Recompute all digits backwards. Recover the rank with exactly
    # the variable and token order of the received instance.
    x = {i: val ^ probe.flip.get(i, 0) for i, val in word.items()}
    i = 0
    for name in reversed(probe.dummy):
        i = 2*i+x[name]
    for q in reversed(probe.tables):
        basis = probe.tables[q][1]
        free = sorted(g for g in probe.value if len(g) == q and g not in basis)
        for g in reversed(free):
            value, = [probe.value[g][name] for name in g if x[name]]
            i = q*i+value
    y = [x[j] ^ probe.reverse[j] for j in probe.sites]
    hit = {}
    for key, lanes in probe.token.items():
        hit[key], = [site for site, name in lanes.items() if x[abs(name)] == int(name < 0)]
    assert len(set(hit.values())) == 2*probe.k
    # Unused positions are the initial residue of the backward scan.
    free = [[j for j, b in zip(probe.sites, y) if b == v and j not in hit.values()] for v in range(2)]
    for key, j in sorted(hit.items(), reverse=True):
        choices = free[key[0]]
        digit = sum(a < j for a in choices)
        choices.insert(digit, j)
        i = i*len(choices)+digit
    w = sum(y)
    rank = sum(comb(h, j) for j, h in enumerate((t for t, b in enumerate(reversed(y)) if b), 1))
    i = comb(len(y), w)*i+rank
    for sector, z in probe.sectors.items():
        if sector == (x[probe.marker], w):
            return i
        i += z*probe.multiplicity
    raise AssertionError("missing sector")


def altered(p, mapping, rows):
    # Reroute the two occurrences per Q5 edge value at demand six.
    # This differs from simultaneously relabelling the entire variable.
    spectator = p.frees[0][0][0]
    change = 0
    out = []
    for old in p.rows:
        hit = 6 in map(abs, old) and any(-v in old for v in p.real[5, p.source[6]])
        if hit:
            change += 1
        out.append(tuple(mapping[spectator if hit and abs(x) == 6 else abs(x)]
                   * (1 if x > 0 else -1) for x in old))
    assert change == 10 and public(out) is None
    # A false marker pin is allowed here. At 14 it has a witness.
    beta = 1-p.k
    pin = (mapping[2]*(2*beta-1), mapping[3], mapping[4])
    word = public(rows+(pin,))
    if p.last-6 == 14:
        bits = reverse(p, mapping, word)
        assert bits[2] == beta and all(bits[j] for j in range(6, p.last))
    else:
        assert word is None


def lane(model, f):
    def read(start, direction, t, h):
        assert h == 1 and any(direction)
        triple, a, b = model.address_rows(f, start, direction, t, h)
        assert a == b and triple == (a[0], a[1], a[0] ^ a[1])
        return a[0]
    return read


def small():
    for sign in range(2):
        rows = ((-8, 3, 5), (3, 8, 11))
        panel = Panel(rows, sign)
        qs = list(panel.choose())
        assert len(qs) == 9 and len(set(r[0] for r in qs)) == len(qs)
        f = panel.field
        seen = set()
        for bits in product((0, 1), repeat=4):
            word = dict(zip(panel.names, bits))
            if all(any(word[abs(x)] == int(x > 0) for x in r) for r in rows):
                model = Selector(word, rows, sign)
                assert model.Q == f.q
                answer = lane(model, f)
                reads = []

                def get(*r):
                    b = answer(*r)
                    reads.append(b)
                    return b
                assert panel.read(get) == word
                assert len(reads) == 9
                seen.add(tuple(reads))
        print("panel", sign, len(qs), len(seen), len(set(r[0][0][-1] for r in qs)))
        assert len(seen) == 12


def independent_coefficients(model, rows, sign):
    # Read every nonconstant part of the selector in its original units.
    names = sorted({abs(x) for r in rows for x in r})
    prefix = 4+821*1639
    mapping = {i: k for k, i in enumerate(names, prefix+1)}
    y = prefix+len(names)+1
    assert model.prefix_sites == prefix
    obs = model.variables
    assert all(x+y == 1 for x, y in zip(obs[::2], obs[1::2], strict=True))
    result = {j: obs[2*i+1] for i, j in enumerate(names)}
    bits = {mapping[i]: b for i, b in result.items()}
    bits.update({1: 0, y: sign, y+1: 0, y+2: 0})
    assert tuple(obs[2*len(names)+1:2*(len(names)+3):2]) == (sign, 0, 0)
    signed = [tuple(mapping[abs(x)]*(1 if x > 0 else -1) for x in row) for row in rows]
    signed.extend((y if sign else -y, s*(y+1), t*(y+2)) for s, t in product((1, -1), repeat=2))
    assert len(model.records) == 14*len(signed)
    for j, (a, b, c) in enumerate(signed):
        h = y+3+j
        bits[h] = obs[2*(len(names)+3+j)+1]
        assert bits[h] == int(bits[abs(a)] != int(a > 0))
        for r, start in (((1, a, h), 14*j), ((-h, b, c), 14*j+7)):
            k, = [i for i, x in enumerate(model.records[start:start+7]) if x]
            assert k == entry(r, bits)
    return result


def public_rows(p, mapping, rows, probe):
    models = addresses(rows)
    values = []
    for sign, model in enumerate(models):
        current = independent_coefficients(model, rows, sign)
        assert invert(probe, current) == 0
        reverse(p, mapping, current)
        field = printed_field(model.Q)
        assert model.Q == 1 << 38 and model.labels == 1955658671
        start, direction, t, h = single_row(field, 2, 0)
        slots = list(field.sample(start, direction, 649))
        enabled = [j for j, s in enumerate(slots) if all(x & 1 for x in s[1::2])]
        assert enabled == [1] and len(set(slots)) == 649
        hit = lane(model, field)
        value = observe(field, 2, hit)
        assert value == model.evaluate(field, 2) and value
        assert hit(start, direction, 0, 1) == 0
        assert model.evaluate(field, 0) == 1
        values.append(value)
    print("fixed first lead, both public signs", p.k, values)


if __name__ == "__main__":
    small()
    for n, k in product((13, 14, 43), range(2)):
        data = audit(n, k)
        if n == 43:
            public_rows(*data)
