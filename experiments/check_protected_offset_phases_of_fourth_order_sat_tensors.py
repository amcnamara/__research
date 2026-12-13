"""Offset binding at forced values, unrestricted choice at flexible values."""

from itertools import product

from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import (
    Miniature, coordinate, encode, factor_power, inconsistent_five, parity,
    sites, unit_evaluation,
)


def small():
    cases = {"unreachable": 0, "flexible": 0, "forced0": 0, "forced1": 0}
    legal = all_words = sections = 0
    for relation in range(16):
        allowed = [(a, b) for a, b in product((0, 1), repeat=2)
                   if (relation >> (2*a+b)) & 1]
        test = Miniature(allowed)
        assert len(test.basis) == len(allowed)
        kernel, coset = test.split()
        all_words += len(kernel)+len(coset)
        expected = {}
        for a, b in allowed:
            e = factor_power((1 << a) | (1 << (2+b)))
            assert e.bit_count() == test.t
            assert test.syndrome(e) == test.sigma
            assert parity(e & test.y) == a
            expected[e] = a
            legal += 1
        # Decode every input index for every raw basis element using the unit columns.
        for tensor in test.raw:
            vector = encode(tensor)
            for ix in product(range(4), repeat=4):
                address = coordinate(tuple(1 << j for j in ix))
                assert ((vector >> address) & 1) == int(ix in tensor)
                sections += 1
            assert parity(vector & test.mu) == parity(
                vector & (unit_evaluation(2)^unit_evaluation(3)))
        actual = {z: parity(z & test.y) for z in coset if z.bit_count() <= test.t}
        assert actual == expected
        odd = [z.bit_count() for z in kernel if parity(z & test.y)]
        answers = set(actual.values())
        if len(answers) < 2:
            assert not odd
            cases["forced"+str(next(iter(answers))) if answers else "unreachable"] += 1
        else:
            assert min(odd) <= 2*test.t
            cases["flexible"] += 1
    print("Explicit 65536-bit words, small representatives, unit sections, cases",
          all_words, legal, sections, cases, flush=True)


def decoy():
    blocks, compat = inconsistent_five()
    all_masks = [sum(1 << x for x in block) for block in blocks]
    active = sum(1 << j for v in blocks[:5] for j in v[1:])

    def count_positions(allowed):
        """Every nonzero three-index fiber in a symmetric compatibility indicator."""
        fibers = entries = 0
        for i in sites(allowed):
            after_i = allowed & compat[i]
            for j in sites(after_i):
                after_j = after_i & compat[j]
                for k in sites(after_j):
                    tail = after_j & compat[k]
                    assert all(parity(tail & candidates) for candidates in all_masks)
                    fibers += 1
                    entries += tail.bit_count()
        return fibers, entries

    def selections(step, eligible):
        if step == len(blocks):
            return 1
        return sum(selections(step+1, eligible & compat[i])
                   for i in sites(eligible & all_masks[step]))

    for h in (0, 1):
        # Swap orientation of the external decision bit.
        selected = blocks[5][1-h]
        active_value = 1-h
        decoy_labels = active | (1 << blocks[5][1]) | (1 << blocks[6][0])
        assert ((decoy_labels >> selected) & 1) == active_value
        count = count_positions(decoy_labels)
        assert selections(0, decoy_labels) == 0
        for free in (0, 1):
            real = sum(1 << block[0] for block in blocks[:6]) | (1 << blocks[6][free])
            assert count_positions(real) == (7**3, 7**4)
            assert ((real >> selected) & 1) == h
        assert selections(0, (1 << len(compat))-1) == 2
        print("Fourth-order false marker, active three-fibers and entries",
              active_value, *count, flush=True)

    L = len(compat)
    Q = 1 << (64*L-1).bit_length()
    U = Q*Q//2
    delta = 63*U//64
    t = U**4
    lower = 9*delta**4//4
    assert 2*t < lower <= Q**8
    print("Symbolic profile only, labels, field, signs, radius, odd lower", L, Q, Q**8, t, lower)


if __name__ == "__main__":
    small()
    decoy()
