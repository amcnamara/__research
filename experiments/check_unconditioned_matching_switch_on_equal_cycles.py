"""Check a common seventeen-clause attachment on the eight-cycle padding fixture."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random

from check_equal_cycle_leaf_evidence import (
    base_controls, factor_controls, join_controls, lifted_copy, splice,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, microscopic_atom
from ordered_transfer_for_pinned_leaf_matchings import OrderedLeafTransfer
from unconditioned_three_occurrence_native_sources import (
    COLD, PendantNetwork, cheapest_trees, pendant_rows, thermal_table, uniqueness_sign,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def fixture():
    n = 8
    chords = [(u, u+4) for u in range(4)]
    ring, cut, _, _, girth = base_controls(n, chords, 1)
    punctured, spacing = lifted_copy(ring, chords, cut)
    hard, _ = join_controls(n, punctured, cut, spacing, list(combinations(range(4), 2)), girth)
    unit, _ = lifted_copy(ring, chords, ())
    inlet = (2*chords[1][0], 2*chords[1][1]+1)
    outlet = (2*chords[2][0], 2*chords[2][1]+1)
    filler, _ = splice(unit, unit, outlet, inlet)
    hard_edge = min((u, v) for u, v in hard[2] if u//(2*n) != v//(2*n))
    joined, _ = splice(hard, filler, hard_edge, inlet)
    for colors in (hard, filler, joined):
        factor_controls(colors, n)
    return (hard, filler, joined), hard_edge, inlet


def literal_table(decorated):
    # Fix the common anchor and closing pad to zero. The other private names
    # range freely, giving the reduced single-clause table without either factor.
    anchor, last, blocks = print_native([(1, 2, 3)], decorated)
    masks = literal_masks(blocks[0])
    h = []
    private_count = 1 << (last-anchor-1)
    for j in range(4):
        raw = (1 << j)-1
        hist = Counter(loss(masks, raw | (bits << anchor)) for bits in range(private_count))
        h.append(sum(n*COLD**score for score, n in hist.items()))
    assert tuple(h) == thermal_table(decorated, COLD)
    return tuple(h), 4*private_count


def tree_masses(shape, h):
    @cache
    def sums(node):
        values = [Fraction(1), Fraction(1)]
        for x, y in node:
            left, right = sums(x), sums(y)
            for b in (0, 1):
                values[b] *= sum(h[1-b+i+j]*left[i]*right[j]
                                 for i, j in product(range(2), repeat=2))
        return tuple(values)
    return sums(shape)


def build(colors, shape, decorated, masses, bond):
    edges = [(u+1, v+1) for color in colors for u, v in color]
    matching = edges[-len(colors[2]):]
    rows = pendant_rows(edges, matching, shape)
    law = PendantNetwork(rows, decorated)
    assert law.matched and len(rows) == 18*len(edges)
    assert len(law.core_edges) == len(edges) and not any(law.flip.values())
    for _, _, root, _, table in law.core_edges:
        assert law.message[root] == masses and table == bond
    return law


def exponents(law, word):
    return Counter((word[u-1] ^ a) + (word[v-1] ^ b)
                   for u, v, _, (a, b), _ in law.core_edges)


def switch_controls(laws, hard_edge, filler_edge, bond):
    hard, filler, joined = laws
    assert len(joined.clauses) == len(hard.clauses) + len(filler.clauses)
    rng = Random(527)
    a0, b0 = hard_edge
    c0, d0 = filler_edge
    x = [rng.randrange(2) for _ in hard.ports]
    y = [rng.randrange(2) for _ in filler.ports]
    kappa = bond[0]*bond[2]/bond[1]**2
    for a, b, c, d in product(range(2), repeat=4):
        x[a0], x[b0], y[c0], y[d0] = a, b, c, d
        prior, extra, new = (exponents(law, w) for law, w in zip(laws, (x, y, x+y)))
        powers = [new[j]-prior[j]-extra[j] for j in range(3)]
        multiplier = prod(value**p for value, p in zip(bond, powers))
        exceptional = kappa**(-1 if a == b else 1)
        assert multiplier == (exceptional if (a, b) == (1-c, 1-d) else 1)
        assert multiplier == bond[a+d]*bond[b+c]/(bond[a+b]*bond[c+d])

    # Multiply the complete absolute weights on the 96-site fixture in an
    # exceptional case. The common dyadic denominator occurs once per main edge.
    x[a0], x[b0], y[c0], y[d0] = 0, 0, 1, 1
    denominator = max(v.denominator for v in bond)
    assert all(denominator % v.denominator == 0 for v in bond)
    integer = [v.numerator*(denominator//v.denominator) for v in bond]
    def absolute_numerator(law, word):
        counts = exponents(law, word)
        return (1 << (len(law.clauses)+1))*prod(integer[j]**n for j, n in counts.items())
    old_num, extra_num, new_num = (absolute_numerator(law, word)
                                   for law, word in zip(laws, (x, y, x+y)))
    assert 2*new_num*integer[0]*integer[2] == old_num*extra_num*integer[1]**2
    return kappa


def perfect_controls(law):
    sites = len(law.ports)
    raw = {v: (v-1)%2 if v <= sites else 1 for v in law.flip}
    assert not literal_score(law.clauses, raw)
    packed = sum(value << (v-1) for v, value in raw.items())
    anchor, last, blocks = print_native(law.clauses, law.decorated)
    for root in (0, 1):
        full = lift_word(law.clauses, packed, law.decorated, root, False)
        bits = full.to_bytes((last+7)//8, "little")
        word = {i+1: (bits[i//8] >> (i%8)) & 1 for i in range(last)}
        assert word[anchor] == root and all(word[v] == b for v, b in raw.items())
        assert all(not literal_score(block, word) for block in blocks)
    return len(raw), len(law.clauses), last, 2*sum(map(len, blocks))


def small_transfer(shape, decorated):
    edges = list(combinations(range(1, 5), 2))
    rows = pendant_rows(edges, ((1, 2), (3, 4)), shape)
    law = PendantNetwork(rows, decorated, Fraction(1, 2))
    order = (3, 1, 4, 2)
    transfer = OrderedLeafTransfer(law, order)
    exact = sum(law.weight(dict(zip(order, bits))) for bits in product(range(2), repeat=4))
    assert transfer.width == 3 and transfer.partition() == exact
    microscopic_atom(law, transfer.sample(Random(1996)))
    return len(rows)*(25 if decorated else 19)


def main():
    colors, hard_edge, filler_edge = fixture()
    shape = cheapest_trees(thermal_table(False, COLD), 17)[1][17]
    for decorated, floor in ((False, 57544705852), (True, 43030320585)):
        h, literal_words = literal_table(decorated)
        lo, hi = masses = tree_masses(shape, h)
        bond = tuple(lo*h[j] + hi*h[j+1] for j in range(3))
        normalized = tuple(x/lo for x in bond)
        assert 0 < normalized[0] < normalized[1] < normalized[2]
        assert uniqueness_sign(normalized) < 0
        laws = [build(c, shape, decorated, masses, bond) for c in colors]
        kappa = switch_controls(laws, hard_edge, filler_edge, bond)
        assert floor < 10**12*kappa < floor+1
        assert kappa > Fraction(1, 25) and (1+kappa)**2/(4*kappa) < 7
        print("decorated, literal private words, switch frames, floor(10^12 kappa)",
              decorated, literal_words, 16, floor)
        print("joined raw names, source clauses, native names, rows at both anchors",
              perfect_controls(laws[-1]))
        print("K4 exact transfer draw, printed rows", small_transfer(shape, decorated))


if __name__ == "__main__":
    main()
