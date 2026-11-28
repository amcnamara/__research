"""Exact native Fano block contrast and reverse moments after cutting the articulation chain."""

from fractions import Fraction as F
from itertools import product
from math import prod

from gram_on_a_linear_nae_core import EDGES
from physical_fano_block_transfer import contract, printed_block


def literal_partition(passing, failing):
    def weight(term, bits):
        if term.kind == "pin":
            return 1
        return passing if len(set(bits)) > 1 else failing
    return contract(printed_block(), weight, int.__add__, int.__mul__, 0)


def quartet_partition(passing, failing):
    """Sum each Fano packet, shifted helper, four-copy edge and core triangle in turn."""
    words = list(product((0, 1), repeat=4))
    agree = sum(count*passing**(6-j)*failing**j for j, count in ((0, 5), (1, 6), (3, 4), (6, 1)))
    mixed = sum(count*passing**(6-j)*failing**j for j, count in ((1, 10), (2, 5), (4, 1)))
    quartet = {}
    for x in words:
        uniform = sum(len({v for i, v in enumerate(x) if i != omit}) == 1 for omit in range(4))
        quartet[x] = agree**uniform*mixed**(4-uniform)

    def four_rows(loss):
        return passing**(4-loss)*failing**loss

    helpers = {}
    for u, z in product(words, repeat=2):
        weight = 1
        for shift in (1, 2, 3):
            weight *= sum(four_rows(sum(u[i] == 1-z[(i+shift) % 4] == h for i in range(4)))
                          for h in (0, 1))
        helpers[u, z] = weight
    edges = {}
    for x, y in product(words, repeat=2):
        edges[x, y] = sum(quartet[z]*helpers[x, z]*helpers[y, z]*
                          four_rows(sum(a == b == c for a, b, c in zip(x, y, z))) for z in words)
    result = [0]*4
    for triple in product(words, repeat=3):
        x, middle, y = triple
        contribution = quartet[x]*quartet[middle]*quartet[y]
        for i, j in EDGES:
            contribution *= edges[triple[i], triple[j]]
        result[x[0]+2*y[0]] += contribution
    return result


def contrast_certificate():
    # 136 free bits at fixed endpoints and at most binom(228,j) choices per word.
    base = 1 << 365
    values, width = literal_partition(base+1, base)
    assert width == 12 and values[0] == values[3] and values[1] == values[2]
    assert quartet_partition(base+1, base) == values
    a, b = [[(v >> (365*j)) & (base-1) for j in range(229)] for v in values[:2]]
    assert max(values).bit_length() <= 365*229
    assert (a[0], b[0]) == (257*5**24, 512*5**24)
    assert a[-1] == b[-1] == 2**136 and b[-2]-a[-2] == 2**135
    assert all(a[j] < b[j] for j in range(228))
    cross = [a[j+1]*b[j]-a[j]*b[j+1] for j in range(228)]
    assert min(cross) >= 0 and sum(v > 0 for v in cross) > 0
    gaps = [y-x for x, y in zip(a, b)]
    for j, weight in enumerate(b):
        total = gaps[j]+(gaps[j-1] if j else 0)
        assert 2*weight <= 5*total and 10*total <= 7*weight
    for passing, failing in ((1, 0), (2, 1), (3, 2), (5, 1), (5, 4), (1, 1)):
        independent = quartet_partition(passing, failing)
        expected = [sum(c*(passing-failing)**(228-j)*failing**j for j, c in enumerate(coeffs))
                    for coeffs in (a, b, b, a)]
        assert independent == expected == literal_partition(passing, failing)[0]
    return len([v for v in cross if v > 0])


def word_law(word, ratio, cuts=()):
    value = F(1, 2)
    for i, (x, y) in enumerate(zip(word, word[1:])):
        value *= F(1, 2) if i in cuts else (ratio if x != y else 1)/(1+ratio)
    return value


def moment_controls():
    words = list(product((0, 1), repeat=7))
    cases = 0
    for ratio in (F(1, 4), F(1, 2), F(257, 512)):
        p = [word_law(v, ratio) for v in words]
        for mask in range(64):
            cuts = {i for i in range(6) if mask >> i & 1}
            q = [word_law(v, ratio, cuts) for v in words]
            factor = 2*(1+ratio**2)/(1+ratio)**2
            assert sum(p) == sum(q) == 1 and sum(x*x/y for x, y in zip(p, q)) == factor**len(cuts)
            if cuts:
                # Nonuniform, non-Markov interval laws, independently normalized.
                starts = [0, *(i+1 for i in sorted(cuts)), 7]
                pieces = list(zip(starts, starts[1:]))
                factors = []
                for lo, hi in pieces:
                    weights = {v: 1+(3*sum(v)+5*int(v[0] == v[-1])+lo) % 7
                               for v in product((0, 1), repeat=hi-lo)}
                    total = sum(weights.values())
                    factors.append({v: F(w, total) for v, w in weights.items()})
                arbitrary = [prod(table[v[lo:hi]] for (lo, hi), table in zip(pieces, factors))
                             for v in words]
                assert sum(arbitrary) == 1
                assert sum(x*x/y for x, y in zip(p, arbitrary)) >= factor**len(cuts)
            cases += 1
    return cases


def conditional_checks():
    # Rational square-root activities make the affinity comparisons exact.
    trials = 0
    pairs = list(product((0, 1), repeat=2))
    vectors = ((0, 1), (1, 0), (1, 1), (1, 2), (3, 1), (2, 5))
    for root in (F(3, 4), F(4, 5), F(9, 10)):
        ratio = root**2
        floor = ratio*(1-ratio)/(2*(1+ratio))
        for left, right in product((None, 0, 1), repeat=2):
            amplitude = {(x, y): root**((x != y)+int(left is not None and x != left)+
                                        int(right is not None and y != right)) for x, y in pairs}
            normalizer = sum(v*v for v in amplitude.values())
            determinant = (amplitude[0, 0]*amplitude[1, 1]-amplitude[0, 1]*amplitude[1, 0])/normalizer
            assert determinant >= floor
            for u, v in product(vectors, repeat=2):
                numerator = sum(u[x]*w*v[y] for (x, y), w in amplitude.items())
                denominator = normalizer*sum(z*z for z in u)*sum(z*z for z in v)
                assert numerator**2 <= denominator*(1-floor**2)
                trials += 1
    return trials


def printed_unit_path():
    from high_load_fano_ports import PrintedSharing, available_packets, lift
    from shared_fano_nae_exteriors import fails, wire_packets

    banks = available_packets(5)
    joins = []
    for i in range(4):
        left = [banks[i].pop() for _ in range(2)]
        right = [banks[i+1].pop() for _ in range(3)]
        joins.extend((a, b, 1) for a, b in product(left, right))
    model = PrintedSharing(wire_packets(10, joins))
    for bits in product((0, 1), repeat=5):
        word, loss = lift(model, bits)
        assert loss == sum(x != y for x, y in zip(bits, bits[1:]))
        assert sum(fails(row, word) for row in model.rows) == loss
    return 32*len(model.rows)


if __name__ == "__main__":
    strict = contrast_certificate()
    cases = moment_controls()
    trials = conditional_checks()
    scores = printed_unit_path()
    print(f"916 matching endpoint coefficients, 228 positive contrasts, {strict} strict adjacent ratios, "
          f"{cases} exact cut moments, {trials} conditional product affinities and {scores} native row scores.")
