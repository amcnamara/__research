"""Compare exterior support counting with signed affine fibers and truncated literal moments."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from random import Random

from check_native_zero_loss_moments_on_regular_sat_lifts import finite_moments, padded_petersen


class AffineRows:
    def __init__(self, rows, signs):
        self.pivots = {}
        for row, sign in zip(rows, signs, strict=True):
            row, sign = self.reduce(row, sign)
            if row:
                self.pivots[row.bit_length()-1] = row, sign
            else:
                assert not sign

    def reduce(self, word, sign=0):
        for bit in sorted(self.pivots, reverse=True):
            if word & (1 << bit):
                row, value = self.pivots[bit]
                word ^= row
                sign ^= value
        return word, sign


def span(words):
    out = {0}
    for word in words:
        out |= {word ^ v for v in out}
    return out


def low_forms(names):
    sites = [1 << j for j in names]
    return sites + [a ^ b for a,b in combinations(sites, 2)]


def star_family(count, pairs, *, cycle=False):
    """Exterior center pairs form a cycle, or successive stars share just one name."""
    stars = [1 << i for i in range(count)]
    fresh = count
    blocks = []
    if cycle:
        cycle_names = list(range(fresh, fresh+count))
        fresh += count
    for i in range(count):
        if cycle:
            ports = [cycle_names[i], cycle_names[(i+1) % count]]
        elif i:
            ports = [blocks[-1][-1]]
        else:
            ports = []
        more = 2*pairs-len(ports)
        ports += list(range(fresh, fresh+more))
        fresh += more
        blocks.append(ports)
    rows = [stars[i] | (1 << a) | (1 << b) for i, ports in enumerate(blocks)
            for a,b in zip(ports[::2], ports[1::2])]
    exteriors = list(range(count, fresh))
    return blocks, rows, exteriors


def signature_table(law, exteriors):
    # Reduce each exterior once; combine their characters independently of the row order.
    names = [(1 << site, *law.reduce(1 << site)) for site in exteriors]
    table = defaultdict(list)
    for word, key, sign in names:
        table[key].append((word, sign))
    for (a, ka, sa), (b, kb, sb) in combinations(names, 2):
        table[ka ^ kb].append((a ^ b, sa ^ sb))
    return table


def affected(table, keys):
    names = 0
    for key in keys:
        for word, _ in table.get(key, ()):
            names |= word
    return names


def one_parity_classes():
    blocks, rows, ext = star_family(5, 30)
    law = AffineRows(rows, [(i%5) < 2 for i in range(len(rows))])
    table = signature_table(law, ext)
    assert 0 not in table
    types = Counter()
    for key, reports in table.items():
        names = affected(table, [key])
        types[names.bit_count()] += 1
        if len(reports) > 1:
            assert all(a & b == 0 for (a,_),(b,_) in combinations(reports, 2))
            pivots = [p for p, ports in enumerate(blocks) if set(ports).issuperset(
                x for x in ext if names & (1 << x))]
            assert len(pivots) == 1
            natural = {1 << a | 1 << b for a,b in zip(blocks[pivots[0]][::2],
                                                       blocks[pivots[0]][1::2])}
            if reports[0][0] in natural:
                assert {w for w,_ in reports} == natural
            else:
                assert len(reports) == 2
    assert set(types) == {1, 2, 4, 60}
    assert [affected(table, [law.reduce(1 << i)[0]]).bit_count() for i in range(5)] == [60]*5
    assert not affected(table, [0])
    return sum(map(len, table.values())), dict(sorted(types.items()))


def exact_histories():
    blocks, rows, ext = star_family(3, 2)
    rng = Random(19937)
    signs = [rng.getrandbits(1) for _ in rows]
    law = AffineRows(rows, signs)
    n = max(ext) + 1
    worlds = [x for x in range(1 << n)
              if all((x & row).bit_count() % 2 == sign for row, sign in zip(rows, signs))]
    table = signature_table(law, ext)
    forms = low_forms(ext)
    tests = outcomes = soft = 0
    families = [[1 << i for i in range(3)], [rows[0], 1 << 0], [rows[0] ^ rows[1]]]
    for _ in range(30):
        families.append([rng.randrange(1 << n) for _ in range(rng.randint(1, 4))])
    for obs in families:
        fibers = defaultdict(list)
        for x in worlds:
            z = sum(((x & v).bit_count() % 2) << i for i,v in enumerate(obs))
            fibers[z].append(x)
        keys = span([law.reduce(v)[0] for v in obs])
        assert len(keys) == len(fibers)
        assert all(len(fiber)*len(keys) == len(worlds) for fiber in fibers.values())
        expected = affected(table, keys)
        offsets = {v: law.reduce(v) for v in forms}
        for z, fiber in fibers.items():
            conditioned = AffineRows(rows + obs, signs + [(z >> i) & 1 for i in range(len(obs))])
            names = 0
            for form in forms:
                val = sum((-1)**((x & form).bit_count()%2) for x in fiber)
                residual, sign = conditioned.reduce(form)
                assert val == (0 if residual else (-1)**sign*len(fiber))
                assert (val != 0) == (offsets[form][0] in keys)
                if val:
                    names |= form
                tests += 1
            assert names == expected
            outcomes += 1
        weights = {z: (z*z+1) % 5 for z in fibers}
        for form in forms:
            if offsets[form][0] not in keys:
                assert sum(weights[z]*(-1)**((x & form).bit_count()%2)
                           for z,fiber in fibers.items() for x in fiber) == 0
                soft += 1
    return len(worlds), len(families), outcomes, tests, soft


def lower_and_cycle():
    # Nonadjacent pivots have pairwise disjoint exterior neighborhoods.
    blocks, rows, ext = star_family(11, 30)
    law = AffineRows(rows, [int(i%3 == 0) for i in range(len(rows))])
    table = signature_table(law, ext)
    receipts = []
    for t in range(1, 7):
        pins = [2*i for i in range(t)]
        keys = span([law.reduce(1 << i)[0] for i in pins])
        assert len(keys) == 1 << t
        names = affected(table, keys)
        mandatory = {v for i in pins for v in blocks[i]}
        assert len(mandatory) == 60*t
        assert all(names & (1 << j) for j in mandatory)
        receipts.append(names.bit_count())
    menu = [law.reduce(1 << i)[0] for i in range(0, 7, 2)]
    menu += [law.reduce(v)[0] for v in [
        1 << blocks[0][0], 1 << blocks[2][4], (1 << blocks[0][0]) ^ (1 << blocks[0][2]),
        (1 << blocks[2][0]) ^ (1 << blocks[6][3]), (1 << blocks[5][2]) ^ (1 << blocks[5][4]),
    ]]
    maxima = []
    for t in range(1, 5):
        sizes = [affected(table, span(chosen)).bit_count() for chosen in combinations(menu, t)]
        assert max(sizes) == 60*t
        maxima.append((len(sizes), max(sizes)))
    # With a cycle, more pivots than independent observations can be fixed.
    cycle, rows, ext = star_family(11, 3, cycle=True)
    law = AffineRows(rows, [i%2 for i in range(len(rows))])
    fixed = [law.reduce(1 << i)[0] for i in range(len(cycle))]
    keys = span(fixed[:-1])
    assert len(keys) == 1 << (len(cycle)-1) and all(key in keys for key in fixed)
    assert affected(signature_table(law, ext), keys).bit_count() == len(ext)
    return receipts, maxima, (len(cycle)-1, len(cycle), len(ext))


def row_unions():
    blocks, rows, ext = star_family(4, 3)
    rng = Random(7979)
    low = low_forms(ext)
    boundary = {0: 0}
    for i, row in enumerate(rows):
        new = {value ^ row: mask | (1 << i) for value, mask in boundary.items()}
        assert boundary.keys().isdisjoint(new)
        boundary.update(new)
    def sites(mask):
        out = 0
        for i, row in enumerate(rows):
            if mask & (1 << i):
                out |= row
        return out
    families = [[r ^ (1 << (i//3)) for i, r in enumerate(rows) if i % 3 == 0]]
    families += [rng.sample(low, rng.randint(1, 4)) for _ in range(240)]
    steps = exceptions = fixed_tests = 0
    for generators in families:
        proxy = span(generators)
        initial = 0
        for generator in generators:
            initial |= generator
        def witnesses(form):
            return [(boundary[form ^ u], u) for u in proxy if form ^ u in boundary]
        pivots = {}
        for i in range(len(blocks)):
            choices = witnesses(1 << i)
            if choices:
                pivots[i] = rng.choice(choices)
        subset = 0
        known = initial
        exceptional_rows = set()
        pin_tests = [(1 << i, mask, 1) for i,(mask, _) in pivots.items()]
        rng.shuffle(pin_tests)
        ext_tests = []
        for form in low:
            choices = witnesses(form)
            if choices:
                mask, _ = rng.choice(choices)
                ext_tests.append((form, mask, form.bit_count()))
        rng.shuffle(ext_tests)
        for stage, tests in enumerate([pin_tests, ext_tests]):
            for form, mask, m in tests:
                new = mask & ~subset
                fresh = sites(new) & ~known
                k, f = new.bit_count(), fresh.bit_count()
                if k:
                    assert f <= k+m-1
                    if stage and 2*f > 3*k:
                        assert k == 1 and fresh == form and m == 2
                        i = new.bit_length()-1
                        assert i//3 in pivots and i not in exceptional_rows
                        assert witnesses(1 << (i//3))
                        exceptional_rows.add(i)
                        exceptions += 1
                else:
                    assert f == 0
                subset |= new
                known |= fresh
                assert form & ~known == 0
                steps += 1
            if stage == 0:
                assert len(pivots) <= subset.bit_count()
                assert 143*subset.bit_count() <= 160*initial.bit_count()
                # A forest of row edges supports no nonzero even exterior vector.
                assert len(span([u for _, u in pivots.values()])) == 1 << len(pivots)
                fixed_tests += len(pivots)
        assert len(exceptional_rows) <= 3*len(pivots)
        assert 429*subset.bit_count() <= 17060*len(generators)
        assert 143*(known >> len(blocks)).bit_count() <= 10928*len(generators)
    assert exceptions and fixed_tests
    return len(families), steps, fixed_tests, exceptions


def truncated_core():
    clauses = padded_petersen()
    model, entries = finite_moments(clauses)
    pivots = {abs(row[0]) for row in clauses}
    exteriors = set(model.names) - pivots
    # The parent core has no global odd word. Directly use its local moment entries.
    forms = [model.bit[i] for i in exteriors]
    forms += [model.bit[i] ^ model.bit[j] for i,j in combinations(sorted(exteriors), 2)]
    assert all(entries.get(q, 0) == 0 for q in forms)
    by_pin = Counter()
    checked = 0
    for pin in model.names:
        word = model.bit[pin]
        assert entries.get(word, 0) == 0
        marked = 0
        for q in forms:
            value = entries.get(word ^ q, 0)
            if value:
                marked |= q
            checked += 1
        by_pin[marked.bit_count()] += 1
        assert marked.bit_count() == (60 if pin in pivots else 1)
    return len(clauses), checked, dict(sorted(by_pin.items()))


def constants():
    L = Fraction(39,20)
    unary, pair = Fraction(169,160), Fraction(3,2)
    cycle = Fraction(9,160)
    first = 2/(L-unary)
    fixed = 1 + cycle*first
    # The coefficients after substituting the rank estimate are positive.
    assert unary-pair+15*cycle > 0 and L/(L-pair)*(unary-pair)+(15*L/(L-pair)-1)*cycle > 0
    base = 2 + (unary-pair)*first + 15*fixed
    q = base/(L-pair)
    names = L*q-fixed
    assert q == Fraction(17060,429) and names == Fraction(10928,143)
    assert q + Fraction(40,9) < 48
    assert Fraction(10,9)*(2*Fraction(171,580)+Fraction(2,48)+Fraction(2,48)) < 1
    return q, names


if __name__ == "__main__":
    print("Literal one-parity forms and nonempty exterior class histogram", one_parity_classes())
    print("Perfect words, parity families, positive histories, hard signs, soft zeros", exact_histories())
    print("Six disjoint-pivot ranks, mixed-menu maxima and dependent-pivot cycle", lower_and_cycle())
    print("Proxy families, union steps, fixed pivots and single-row charges", row_unions())
    print("Contradictory rows, conditional exterior comparisons, marked names per raw pin", truncated_core())
    print("Certified row and exterior-name coefficients per parity rank", constants())
