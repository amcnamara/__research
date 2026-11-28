"""Low-order uniform failure data, native word selection and cold scores for proper XOR packets."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from neutral_pair_entropy_sat import compile_neutral_sat
from sampling_zero_valid_physical_parity_tables import table_index
from signed_pair_summaries_on_affine_sat import clauses_for
from trellis_for_affine_path_evidence import profile


def regular_scopes(side, rng):
    """Three independent uniform partitions of the same 24*side rows into size-24 groups."""
    parts = []
    for part in range(3):
        labels = [part*side+i+1 for i in range(side) for _ in range(24)]
        rng.shuffle(labels)
        parts.append(labels)
    return tuple(zip(*parts))


def recover_charges(scopes, loss):
    """Read the sign on each distinct triple using only exact scalar loss queries."""
    query = cache(loss)
    charges = 0
    for i, scope in enumerate(scopes):
        difference = 0
        for size in range(4):
            for selected in combinations(scope, size):
                difference += (-1)**size*query(sum(1 << (v-1) for v in selected))
        if abs(difference) != 4:
            raise ValueError("the supplied loss needs one XOR packet per distinct scope")
        charges |= int(difference == 4) << i
    return charges


def finite_scopes():
    return tuple((i+1, j+6, k+11) for i, j, k in product(range(5), repeat=3) if not i == j == k)


def image_words(scopes, variables):
    words = [0]
    for v in range(1, variables+1):
        column = sum(1 << i for i, row in enumerate(scopes) if v in row)
        words.extend([w ^ column for w in words])
    return words


def literal_failures(scopes, charges, variables):
    """Pack the failure events of literal printed clauses across every old word in truth-table bits."""
    assignments = 1 << variables
    full = (1 << assignments)-1
    inputs = {}
    for i in range(variables):
        run = 1 << i
        inputs[i+1] = full//((1 << (2*run))-1)*(((1 << run)-1) << run)
    clauses = clauses_for(scopes, charges)
    failures = []
    for i, (a, b, c) in enumerate(scopes):
        packet = 0
        for clause in clauses[4*i:4*i+4]:
            false = full
            for lit in clause:
                false &= full ^ inputs[lit] if lit > 0 else inputs[-lit]
            assert not packet & false
            packet |= false
        expected = inputs[a] ^ inputs[b] ^ inputs[c]
        assert packet == (expected ^ (full if charges >> i & 1 else 0))
        failures.append(packet)
    return failures


def compare_moments(scopes, yes, no, variables):
    first, second = [literal_failures(scopes, signs, variables) for signs in (yes, no)]
    total = 1 << variables
    checked = 0
    for i, (a, b) in enumerate(zip(first, second)):
        assert a.bit_count() == b.bit_count() == total//2
        checked += 1
        for j in range(i):
            aa, bb = a & first[j], b & second[j]
            assert aa.bit_count() == bb.bit_count() == total//4
            checked += 1
            for k in range(j):
                assert (aa & first[k]).bit_count() == (bb & second[k]).bit_count() == total//8
                checked += 1
    rows = [sum(1 << (x-1) for x in scope) for scope in scopes]
    seen = {}
    for i, j in combinations(range(len(rows)), 2):
        mask = rows[i] ^ rows[j]
        sign = ((no >> i) ^ (no >> j)) & 1
        if (mask, 1 ^ sign) in seen:
            k, l = seen[mask, 1 ^ sign]
            assert (first[i] & first[j] & first[k] & first[l]).bit_count() == total//8
            assert not second[i] & second[j] & second[k] & second[l]
            return checked, (i, j, k, l)
        seen[mask, sign] = (i, j)
    raise AssertionError("expected a four-row charge that separates the finite signings")


def source_partition(histogram, rows):
    return sum(count << (256*(rows-loss)) for loss, count in histogram.items())


def neutral_masks(scopes, signing, words, hist):
    obj = compile_neutral_sat(clauses_for(scopes, signing))
    p, width = len(obj.baseline_bits), obj.rounds.width
    assert p == 20*len(scopes)+4 and len(obj.reward_bits) == 2*p and width < 36*p
    # All original source variables are used, including those outside a particular packet.
    final = {5*(slot+1): slot for slot in range(len(obj.clauses))}
    for word in words:
        old = {v: (word >> (v-1)) & 1 for v in obj.variables}
        physical = obj.rounds.expand(obj.logical_word(1, 1, old))
        assert physical.bit_count() == width//2 and obj.rounds.matching_accepts(physical)
        failed_slots = []
        for i, (scope, mask) in enumerate(obj.rounds.gate_tables):
            if not (mask >> table_index(scope, physical)) & 1:
                failed_slots.append(final[i])
        literal = [j for j, row in enumerate(obj.clauses)
                   if not any(old[abs(lit)] == (lit > 0) for lit in row)]
        assert failed_slots == literal
    z = Fraction(source_partition(hist, len(scopes)), 1 << (256*len(scopes)))
    odds = Fraction(1, 1 << p)+(1 << p)*z
    envelope = 1 << ((width+199)//200)
    if 0 in hist:
        assert odds/envelope > 1 << (4*p//5)
    else:
        assert odds*envelope < Fraction(1, 1 << (4*p//5))
    return width


def finite_control():
    scopes = finite_scopes()
    rows, variables = len(scopes), 15
    assert rows == 120 and set(Counter(v for row in scopes for v in row).values()) == {24}
    reached = {1}
    for _ in range(variables):
        reached.update(v for row in scopes if reached.intersection(row) for v in row)
    assert reached == set(range(1, variables+1))
    image = image_words(scopes, variables)
    assert len(set(image)) == 1 << 13
    gauge = next(i for i, w in enumerate(image) if w.bit_count() == rows//2)
    yes, no = image[gauge], 0x5c14312c5cabfc07eb76709163cc97
    assert yes.bit_count() == no.bit_count() == 60
    low, four = compare_moments(scopes, yes, no, variables)
    hist, far, odd = [Counter((word ^ signing).bit_count() for word in image)
                      for signing in (yes, no, no ^ 1)]
    assert min(far) == 40 and min(odd) == 41 and hist[0] == far[40] == 4
    probability = Fraction(sum(n for j, n in hist.items() if 4*j < rows), len(image))
    assert probability == Fraction(1, 512)
    yes_mass, no_mass = source_partition(hist, rows), source_partition(far, rows)
    gap = (yes_mass//no_mass).bit_length()-1
    assert yes_mass > no_mass << gap
    assert gap >= 511*rows//8 and gap > 12*(4*rows)
    menu = (0, gauge, 2337, 30519)
    passing = [sum(4*(p ^ image[x]).bit_count() < rows for p in image) for x in menu]
    assert all(Fraction(h, len(image)) == probability for h in passing)
    hits = sum(any(4*(p ^ image[x]).bit_count() < rows for x in menu) for p in image)
    assert hits <= sum(passing)
    for signing in (yes, no, no ^ 1):
        queried = []
        def loss(word):
            queried.append(word)
            return (image[word] ^ signing).bit_count()
        assert recover_charges(scopes, loss) == signing and len(queried) == len(set(queried)) <= 1+7*rows
    widths = [neutral_masks(scopes, signing, (0, gauge, 2359), counts)
              for signing, counts in ((yes, hist), (no, far))]
    assert widths[0] == widths[1]
    return low, four, probability, (min(far), min(odd)), gap, len(queried), widths[0]


def matrix_checks():
    rng = Random(510022)
    assert 3**12 > 2**19
    assert Fraction(11, 4)**5*24**3/8 < 600**2
    assert 600**2*16 < 2**24
    tested = 0
    for side in (7, 11, 23, 67):
        scopes = regular_scopes(side, rng)
        assert len(scopes) == 24*side
        assert set(Counter(v for row in scopes for v in row).values()) == {24}
        assert all(all(part*side < v <= (part+1)*side for part, v in enumerate(row)) for row in scopes)
        for t in range(2, 10, 2):
            r = 24*side
            exact = Fraction(comb(24*(t//2), t), comb(r, t))
            assert exact <= Fraction(t, 2*side)**t
            assert comb(r, 24*(t//2)) >= comb(side, t//2)**24
            tested += 1
    # The finite support has no dependence of size <=3. Check the block overlap bound on 32 orders.
    masks = [sum(1 << (v-1) for v in scope) for scope in finite_scopes()]
    order = list(range(len(masks)))
    min_width = len(masks)
    for _ in range(32):
        rng.shuffle(order)
        widths, *_ = profile(masks, order)
        assert max(widths)*(len(masks)//3-1) >= len(masks)-13
        min_width = min(min_width, max(widths))
    return tested, min_width


if __name__ == "__main__":
    print("Regular ensemble inequalities and minimum tested trellis width", matrix_checks(), flush=True)
    print("Moments, separating four rows, YES pass, NO minima, log gap floor, loss queries and path width",
          finite_control(), flush=True)
