"""Enumerate every prefix mass and rescore complete ordered-transfer draws."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from check_native_sampling_after_summing_private_leaves import full_atom
from evidence_on_private_leaf_bonds import ObservedLeafLaw
from ordered_transfer_for_pinned_leaf_matchings import OrderedLeafTransfer


class BranchTape(Random):
    """Exercise the two integers immediately on either side of a core coin."""

    def __init__(self, coins, seed):
        super().__init__(seed)
        self.coins = iter(coins)

    def randrange(self, stop, *args):
        coin = next(self.coins, None)
        if coin is None:
            return super().randrange(stop, *args)
        chance, bit = coin
        assert not args and stop == chance.denominator
        return chance.numerator - bit


def check_order(law, order, atoms, rng):
    engine = OrderedLeafTransfer(law, order)
    totals = defaultdict(int)
    for word, mass in atoms:
        bits = tuple(word[v] for v in order)
        for i in range(len(bits) + 1):
            totals[bits[:i]] += mass
    assert engine.partition() == totals[()]
    for prefix, expected in totals.items():
        assert engine.prefix_mass(prefix) == expected
    measured_width = 0
    for i in range(len(order) + 1):
        pending = set(order[i:])
        live = sum(bool(pending.intersection(law.neighbors[v])) for v in order[:i])
        measured_width = max(measured_width, live)
    assert engine.width == measured_width
    full_atom(law, engine.sample(rng))
    target = tuple(rng.randrange(2) for _ in order)
    coins = [(totals[target[:i] + (1,)] / totals[target[:i]], bit)
             for i, bit in enumerate(target)]
    word = engine.sample(BranchTape(coins, rng.getrandbits(64)))
    assert tuple(word[v] for v in order) == target
    full_atom(law, word)
    return len(totals), 2


def enumeration(decorated, rng):
    cycle = [(s+i, s+(i % 4)+1) for s in (0, 4) for i in range(1, 5)]
    rows = [(-u, -v, 9+i) for i, (u, v) in enumerate(cycle)]
    rows.extend((i, 4+i, 16+i) for i in range(1, 5))
    cubic = ObservedLeafLaw(rows, decorated, {row[2]: 0 for row in rows})
    assert all(len(cubic.neighbors[v]) == 3 for v in cubic.ports)

    # The first pair is absorbed into fields. The two 2--3 bonds merge,
    # and the 5--6 pair contributes only an absolute constant under core pins.
    mixed_rows = [(7, 1, 2), (-1, 8, 2), (2, -3, 9), (-3, 2, -10),
                  (3, 4, 11), (-4, 5, -12), (5, 6, 13), (1, -5, 14), (4, -6, 15)]
    leaves = range(7, 16)
    evidence = {7: 0, 8: 0, 9: 1, 11: 0, 12: 1, 5: 0, 6: 1}
    mixed = ObservedLeafLaw(mixed_rows, decorated, evidence, Fraction(2, 5), leaves)
    assert 2 not in mixed.neighbors[1] and 3 in mixed.neighbors[2]
    fixed = ObservedLeafLaw(mixed_rows, decorated, evidence | dict.fromkeys(mixed.ports, 1),
                            Fraction(2, 5), leaves)

    prefixes = draws = 0
    for law in (cubic, mixed, fixed):
        all_bits = product((0, 1), repeat=len(law.ports))
        words = (dict(zip(law.ports, bits)) for bits in all_bits)
        atoms = [(word, law.weight(word)) for word in words]
        shuffled = list(law.ports)
        rng.shuffle(shuffled)
        for order in dict.fromkeys((law.ports, law.ports[::-1], tuple(shuffled))):
            counts, samples = check_order(law, order, atoms, rng)
            prefixes += counts
            draws += samples

    for bad in (cubic.ports[:-1], cubic.ports[:-1] + (1,), cubic.ports[:-1] + (9,)):
        try:
            OrderedLeafTransfer(cubic, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a non-permutation")
    return prefixes, draws


def long_path():
    # This path exceeds the usual Python recursion depth. Opposing pair signs
    # give the same sum for each endpoint spin.
    size = 1100
    rows = [(sign*i, sign*(i+1), size+2*i-offset)
            for i in range(1, size) for sign, offset in ((1, 1), (-1, 0))]
    law = ObservedLeafLaw(rows, pins={row[2]: 0 for row in rows}, t=Fraction(1, 2))
    engine = OrderedLeafTransfer(law, range(1, size+1))
    common_sum = law.h[0]*law.h[2] + law.h[1]**2
    exact = (1 << (len(rows)+2)) * common_sum**(size-1)
    assert engine.width == 1 and engine.partition() == exact
    assert engine.prefix_mass((1,)) == exact/2
    return size


if __name__ == "__main__":
    rng = Random(26911)
    for decorated in (False, True):
        print("decorated", decorated, "exact prefixes, complete draws",
              enumeration(decorated, rng))
    print("width-one path sites", long_path())
