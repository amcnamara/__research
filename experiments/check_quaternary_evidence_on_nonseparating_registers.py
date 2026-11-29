"""Count and sample a signed diamond necklace with joint evidence on named chords."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_componentwise_pinned_quaternary_trials import edge_digit, indexed_pins, native_check
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from quaternary_evidence_on_nonseparating_registers import ProtectedQuaternaryEvidence
from recovering_quaternary_addition_from_signed_packets import signed_packet
from reducing_all_closed_quaternary_additions import AllClosedQuaternaryLaw


DIGITS = range(4)
SWAP = (0, 2, 1, 3)
# At ports 0 and 1 the cell touches the incoming and outgoing connectors.
ARCS = ((0, 2), (0, 3), (2, 1), (3, 1), (2, 3))


def print_necklace(charges, rng):
    cells = len(charges) // 4
    assert cells >= 2 and len(charges) == 4*cells
    arcs = [(4*i+u, 4*i+v) for i in range(cells) for u, v in ARCS]
    arcs += [(4*i+1, 4*((i+1) % cells)) for i in range(cells)]
    names = tuple((2*i+1, 2*i+2) for i in range(len(arcs)))
    last = 2*len(arcs)
    rows = []
    for v, charge in enumerate(charges):
        ports = [e for e, uv in enumerate(arcs) if v in uv]
        rng.shuffle(ports)
        frames = []
        for j, e in enumerate(ports):
            tail, _ = arcs[e]
            image = tuple(d if v == tail else -(SWAP[d] if e in (4, 9) else d)
                          for d in DIGITS)
            # Consume the vertex charge once. The printer subtracts its output.
            frames.append(tuple(((1 if j < 2 else -1)*(x - (charge if j == 0 else 0))) % 4
                                for x in image))
        (_, block), last = signed_packet(names, ports, frames, last)
        rows.extend(block)
    shuffle = list(range(1, last+1))
    rng.shuffle(shuffle)
    named = tuple(tuple(shuffle[v-1] for v in pair) for pair in names)
    rows = [tuple((1 if v > 0 else -1)*shuffle[abs(v)-1] for v in rng.sample(row, 3))
            for row in rows]
    rng.shuffle(rows)
    source = AllClosedQuaternaryLaw(rows, names=last+3)
    # Recovered port digits may be permuted or use XOR aliases. Read them in
    # the original physical coordinate system before building the tables.
    enc = []
    for pair in named:
        pins = [indexed_pins(source.law, [pair], [d]).popitem() for d in DIGITS]
        e = pins[0][0]
        assert all(register == e for register, _ in pins)
        images = tuple(x for _, x in pins)
        assert sorted(images) == list(DIGITS)
        enc.append((e, images))
    vertices = {frozenset(table.ports): v for v, table in enumerate(source.law.tables)}
    indices = [vertices[frozenset(enc[e][0] for e, uv in enumerate(arcs) if v in uv)]
               for v in range(4*cells)]
    pair = []
    for i in (0, 1):
        left, right, a, b = indices[4*i:4*i+4]
        pair.append(((a, b), (a, left, b), (a, right, b)))
    return source, named, enc, tuple(pair)


@cache
def cell_counts(crossed):
    """Local counts indexed by charge vector, left/right connector and chord."""
    counts = Counter()
    for left, right, a, b, c, d, e in product(DIGITS, repeat=7):
        h = SWAP[e] if crossed else e
        charges = tuple(x % 4 for x in (a+b-left, right-c-d, c+e-a, d-b-h))
        counts[charges, left, right, e] += 1
    return counts


def matrix(charges, crossed, domain=DIGITS):
    counts = cell_counts(crossed)
    return tuple(tuple(sum(counts[tuple(charges), left, right, e] for e in domain)
                       for right in DIGITS) for left in DIGITS)


def trace_product(tables):
    out = tuple(tuple(int(i == j) for j in DIGITS) for i in DIGITS)
    for table in tables:
        out = tuple(tuple(sum(out[i][j]*table[j][k] for j in DIGITS)
                          for k in DIGITS) for i in DIGITS)
    return sum(out[i][i] for i in DIGITS)


def check_charges():
    # Independent all-charge census of the two protected diamonds.
    tables = [(sum(h), matrix(h, True)) for h in product(DIGITS, repeat=4)]
    profile = (6, 4, 2, 4)
    for l, a in tables:
        for r, b in tables:
            count = sum(a[i][j]*b[j][i] for i in DIGITS for j in DIGITS)
            assert count == 64*profile[(l+r) % 4]
    return len(tables)**2


def check_source(charges, blocks, seed, *, exhaustive=False, automatic=False):
    """Blocks use cell indices and physical center-chord digits."""
    rng = Random(seed)
    cells = len(charges)//4
    source, names, enc, pair = print_necklace(charges, rng)
    converted = []
    for sites, allowed in blocks:
        codes = [enc[5*i+4] for i in sites]
        converted.append((tuple(e for e, _ in codes),
                          tuple(tuple(code[d] for (_, code), d in zip(codes, pattern, strict=True))
                                for pattern in allowed)))
    engine = ProtectedQuaternaryEvidence(source, converted, pair=None if automatic else pair)
    exposed = sum(len(sites) for sites, _ in blocks)
    patterns = prod(len(xs) for _, xs in blocks)
    raw_seeds = patterns * 4**(2*cells+1-exposed)
    padding = len(source.law.padding)
    assert len(engine.chords) == 2*cells+1-exposed and engine.seed_count == raw_seeds << padding

    tables = [matrix(charges[4*i:4*i+4], i < 2) for i in range(cells)]
    unlimited = trace_product(tables)
    # Fixing ANY one ordinary center digit divides every local transfer entry
    # by four. This prices even non-product patterns and arbitrary charges.
    for sites, _ in blocks:
        for i in sites:
            for d in DIGITS:
                single = matrix(charges[4*i:4*i+4], False, (d,))
                assert all(4*single[a][b] == tables[i][a][b] for a, b in product(DIGITS, repeat=2))
    exact = Fraction(unlimited*patterns, 4**exposed)
    assert exact.denominator == 1
    acceptance = Fraction(exact, raw_seeds)
    assert acceptance == Fraction((6, 4, 2, 4)[sum(charges) % 4], 16)
    masks = literal_masks(source.law.rows)

    def read_blocks(word):
        return tuple(tuple(edge_digit(word, names[5*i+4]) for i in sites) for sites, _ in blocks)

    trials = hit_words = 0
    if exhaustive:
        seen = set()
        physical_tables = [allowed for _, allowed in blocks]
        actual_tables = [allowed for _, allowed in converted]
        for expected, choices in zip(product(*physical_tables), product(*actual_tables), strict=True):
            hits = 0
            for ds in product(DIGITS, repeat=len(engine.chords)):
                trials += 1
                values = engine.trial(choices, ds)
                if values is not None:
                    word = source.law.named_word(values)
                    assert read_blocks(word) == expected and loss(masks, word) == 0 and word not in seen
                    seen.add(word)
                    hits += 1
            assert hits == acceptance*4**len(engine.chords)
        hit_words = len(seen)
        assert hit_words == exact

    pads = set()
    used_bits = source.law.names-padding
    for _ in range(16):
        word = engine.draw(rng)
        assert loss(masks, word) == 0
        assert all(values in allowed for values, (_, allowed) in zip(read_blocks(word), blocks))
        pads.add(word >> used_bits)
    assert len(pads) > 1
    native_rows = native_check(source.law.rows, word) if cells == 3 else 0
    if cells == 3:
        count = engine.relative_named_count(Fraction(1, 2), 6, rng=rng)
        target = exact * 2**padding
        assert target/2 <= count <= 3*target/2

    if cells == 64:
        assert exposed == 62 and patterns == 2**62
        assert exact / unlimited == Fraction(1, 2**62)
        assert Fraction(4**(2*cells+1), exact) == 8*2**62
        assert acceptance == Fraction(1, 8)
    return trials, hit_words, 16, native_rows


def main():
    all_charges = check_charges()
    runs = []
    for residue in range(4):
        runs.append(check_source([0, 1, 2, 3, 1, 0, 2, (residue-9) % 4], [],
                                 340+residue, exhaustive=True))
    for cells, blocks in (
        (3, [((2,), ((0,), (2,), (3,)))]),
        (4, [((2, 3), ((0, 0), (1, 2), (2, 1)))]),
        (5, [((2, 4), ((0, 1), (3, 2))), ((3,), ((1,),))]),
        (64, [((i,), tuple((d,) for d in DIGITS if d >> (i % 2) & 1 == i % 2))
              for i in range(2, 64)]),
    ):
        charges = [(i*i+3*i+1) % 4 for i in range(4*cells)]
        charges[-1] = (charges[-1]+2-sum(charges)) % 4
        runs.append(check_source(charges, blocks, 700+cells,
                                 exhaustive=cells in (3, 4), automatic=cells in (3, 64)))
    totals = tuple(map(sum, zip(*runs)))
    print(f"{all_charges} arbitrary charge vectors; {totals[0]} exhaustive residual seeds; "
          f"{totals[1]} distinct named witnesses; {totals[2]} complete draws; "
          f"{totals[3]} lifted rows. 64 cells: evidence 2^-62, conditioned acceptance 1/8.")


if __name__ == "__main__":
    main()
