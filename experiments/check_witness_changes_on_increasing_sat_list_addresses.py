"""Check forced named-bit decreases on ordinary binary lists of proper 3-clauses.

An address and a sign bit are stored for each literal. The mobile clause has
one changing address and two fixed-false literals. Its two endpoint addresses
are fixed true. At its interior addresses, fixed clauses give the addressed
bit alternately the value of x and its complement. A second named bit always
equals the complement of x. Advancing L rows in sequence on a p-bit address
chain forces L(p-2) output decreases on satisfiable inputs, for every choice
of the other returned bits. This test includes both repeated and distinct rows.
"""

from itertools import combinations, product


def expand_units(literal, pad1, pad2):
    return [(literal, a * pad1, b * pad2) for a, b in product((1, -1), repeat=2)]


def expand_equality(left, right, pad):
    return [(a, b, c) for a, b in [(-left, right), (left, -right)] for c in (pad, -pad)]


def encode(rows, width):
    word = 0
    for index, literal in enumerate(literal for row in rows for literal in row):
        address = abs(literal) - 1
        assert 0 <= address < 1 << width
        field = address | (int(literal < 0) << width)
        word |= field << (index * (width + 1))
    return word


def decode(bits, row_count, width):
    literals = []
    for _ in range(3 * row_count):
        name = 1 + (bits & ((1 << width) - 1))
        literals.append(-name if (bits >> width) & 1 else name)
        bits >>= width + 1
    assert bits == 0
    return [tuple(literals[i:i + 3]) for i in range(0, len(literals), 3)]


def satisfies(assignment, rows):
    return all(any(bool(assignment & (1 << (abs(lit) - 1))) == (lit > 0)
                   for lit in row) for row in rows)


def check(filler_pairs, distinct):
    width = 4
    address_chain = [0, 1, 3, 7, 15]
    x, opposite, pad1, pad2 = 5, 6, 9, 10  # one-based literal names
    fixed = []
    for literal in (1, 16, -3, -7, -11):
        fixed.extend(expand_units(literal, pad1, pad2))
    fixed.extend(expand_equality(opposite, -x, pad1))
    for address, phase in zip(address_chain[1:-1], (x, -x, x), strict=True):
        fixed.extend(expand_equality(address + 1, phase, pad1))
    fixed = decode(encode(fixed, width), len(fixed), width)
    base_models = [word for word in range(1 << (1 << width)) if satisfies(word, fixed)]
    mobile = [(1, a, b) for a, b in filler_pairs]
    previous_bits = encode(fixed + mobile, width)
    initial = decode(previous_bits, len(fixed) + len(mobile), width)
    assert all(satisfies(word, initial) for word in base_models)
    steps = drops = 0
    for row_index, (a, b) in enumerate(filler_pairs):
        previous_phases = set()
        for position, address in enumerate(address_chain[1:], start=1):
            mobile[row_index] = (address + 1, a, b)
            bits = encode(fixed + mobile, width)
            assert bits & previous_bits == previous_bits
            assert (bits ^ previous_bits).bit_count() == 1
            previous_bits = bits
            received = decode(bits, len(fixed) + len(mobile), width)
            assert received[:len(fixed)] == fixed
            assert all(len({abs(lit) for lit in row}) == 3 for row in received)
            if distinct:
                assert len({tuple(sorted(row)) for row in received}) == len(received)
            models = [word for word in base_models if satisfies(word, received[len(fixed):])]
            phases = {((word >> (x - 1)) & 1, (word >> (opposite - 1)) & 1)
                      for word in models}
            expected = {(0, 1), (1, 0)} if position == width else {(position % 2, 1 - position % 2)}
            assert phases == expected
            if len(previous_phases) == len(phases) == 1:
                assert previous_phases.isdisjoint(phases)
                drops += 1
            previous_phases = phases
            steps += 1
    assert steps == len(mobile) * width and drops == len(mobile) * (width - 2)
    print(f"{len(mobile)} mobile rows, {len(base_models)} base assignments, "
          f"{steps} one-bit transitions, {drops} forced named output decreases")


if __name__ == "__main__":
    check([(3, 7)] * 7, distinct=False)
    check(list(combinations((3, 7, 11), 2)), distinct=True)
