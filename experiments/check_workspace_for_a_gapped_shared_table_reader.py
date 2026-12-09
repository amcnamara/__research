"""Compile CCZ conditionally from eight phase reads and retain all-table totality."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from random import Random


def masked_ccz(data):
    gates = []
    for mask in range(8):
        copies = [('CX', wire, j) for j, wire in enumerate(data) if mask >> j & 1]
        gates.extend(copies)
        gates.append(('phase',))
        gates.extend(reversed(copies))
    return gates


def gated_toffoli(a, b, target):
    return [('H', target), *masked_ccz((a, b, target)), ('H', target)]


def encode(data, program, address_bits, table_input):
    pin = address_bits + data
    flag = pin + 1
    gates = [('X', pin)]
    if table_input:
        for j in range(data):
            address = 8 + j
            assert address < 1 << address_bits
            prep = [('X', k) for k in range(address_bits) if address >> k & 1]
            gates.extend([*prep, ('bit', address_bits + j), *reversed(prep)])
    for op, *sites in program:
        raw = [address_bits + j for j in sites]
        gates.extend(gated_toffoli(*raw) if op == 'T' else [(op, *raw)])
    gates.extend(gated_toffoli(pin, address_bits + data - 1, flag))
    return gates, flag


def apply(gates, start, address_bits=0, marked=frozenset()):
    """Integer numerators, exact common squared denominator and actual raw queries."""
    state = {start: 1}
    norm = 1
    seen = set()
    addresses = (1 << address_bits) - 1
    for op, *wires in gates:
        after = defaultdict(int)
        for basis, a in state.items():
            if op == 'H':
                bit = 1 << wires[0]
                after[basis & ~bit] += a
                after[basis | bit] += -a if basis & bit else a
                continue
            if op in ('bit', 'phase'):
                address = basis & addresses
                seen.add(address)
                active = address in marked
                if op == 'phase':
                    after[basis] += -a if active else a
                    continue
            else:
                assert op in ('X', 'CX', 'T')
                active = all(basis >> j & 1 for j in wires[:-1])
            after[basis ^ ((1 << wires[-1]) if active else 0)] += a
        state = {k: v for k, v in after.items() if v}
        norm *= 2 if op == 'H' else 1
    assert sum(v * v for v in state.values()) == norm
    return state, norm, seen


def probability(state, norm, wire):
    return Fraction(sum(x * x for b, x in state.items() if b >> wire & 1), norm)


def check():
    rng = Random(574903)
    width = 6
    data_wires = (width, width + 1, width + 2)
    ccz = masked_ccz(data_wires)
    assert sum(g == ('phase',) for g in ccz) == 8
    programs = [
        [('H', 0), ('H', 1), ('T', 0, 1, 2)],
        [('H', 1), ('H', 2), ('T', 0, 1, 2), ('H', 1), ('H', 2), ('T', 0, 1, 2)],
    ]
    active_probabilities = set()
    phase_tests = full_tests = 0
    for calibration in range(256):
        marked = {i for i in range(8) if calibration >> i & 1}
        gamma = len(marked) % 2
        for word in range(8):
            s, norm, seen = apply(ccz, word << width, width, marked)
            assert s == {word << width: -1 if gamma and word == 7 else 1} and norm == 1
            assert seen == {word & subset for subset in range(8)}
            phase_tests += 1
        for program, table_input in product(programs, (False, True)):
            word = rng.randrange(8)
            ordinary, ordinary_norm, _ = apply(program, word)
            target = probability(ordinary, ordinary_norm, 2)
            assert target <= Fraction(1, 3) or target >= Fraction(2, 3)
            supplied = {8 + j for j in range(3) if word >> j & 1}
            junk = {i for i in range(11, 1 << width) if rng.getrandbits(1)}
            table = marked | supplied | junk
            # Also execute the standard-input model on the canonical singleton.
            if calibration == 128 and not table_input:
                table = {7}
            gates, flag = encode(3, program, width, table_input)
            state, norm, seen = apply(gates, 0 if table_input else word << width, width, table)
            assert all(b & ((1 << width) - 1) == 0 for b in state)
            assert all(b >> (flag - 1) & 1 for b in state)
            assert seen <= set(range(11) if table_input else range(8))
            result = probability(state, norm, flag)
            assert result == (target if gamma else 0)
            if gamma:
                active_probabilities.add(result)
            full_tests += 1
    assert active_probabilities == {0, Fraction(1, 4), Fraction(3, 4), 1}
    print('All calibration table / basis identities', phase_tests)
    print('Complete compiled computations on arbitrary padding', full_tests)
    print('Observed active acceptance probabilities', sorted(active_probabilities))


if __name__ == '__main__':
    check()
