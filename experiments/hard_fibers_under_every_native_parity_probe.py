"""Check a common hard restriction underneath all values of a field probe layout."""

from itertools import product


def multiply(x, y):
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return out


def tag(z, multiplier, x, mode, hard, released):
    # The three independently released bits occupy the constant symbol.
    c1 = x | (mode << 2)
    return multiply(multiplier, released ^ multiply(z, c1 ^ multiply(z, hard))) & 3


def triangle_cost(literals):
    # The oriented triangle uses (not literal_i, right_i, not right_(i+1)).
    return min(sum((1-literals[i])+right[i]+(1-right[(i+1)%3]) == 2 for i in range(3))
               for right in product((0, 1), repeat=3))


def main():
    local = {bits: triangle_cost(bits) for bits in product((0, 1), repeat=3)}
    assert all(cost == (not any(bits)) for bits, cost in local.items())
    # The four forbidden patterns on the two hard bits form a tiny contradiction.
    # Large-degree hardness in the theorem uses the published expander family.
    pinned = repaired = refuted = 0
    for z, multiplier in product(range(8), range(1, 8)):
        feasible = set()
        for x, mode, hard, released in product(range(4), (0, 1), range(4), range(8)):
            all_hard_rows = all(hard != pattern for pattern in range(4))
            if x == 2 and (not mode or all_hard_rows) and (mode or (hard == 0 and released == 0)):
                feasible.add(tag(z, multiplier, x, mode, hard, released))
        assert feasible == {tag(z, multiplier, 2, 0, 0, 0)}
        section = {b: next(y for y in range(8) if multiply(multiplier, y)&3 == b)
                   for b in range(4)}
        # Minimal binary representatives give a linear complement for this map.
        assert all(section[a^b] == section[a]^section[b] for a, b in product(range(4), repeat=2))
        for b in range(4):
            values = []
            for hard in range(4):
                residual = b ^ tag(z, multiplier, 2, 1, hard, 0)
                y = section[residual]
                assert tag(z, multiplier, 2, 1, hard, y) == b
                values.append(y)
                for pattern in range(4):
                    literals = (0, (hard^pattern)&1, (hard^pattern) >> 1)
                    assert local[literals] == (hard == pattern)
                    repaired += 1
                for bit in range(3):
                    assert local[(1, 1-((y>>bit)&1), 0)] == 0
            assert values[0]^values[1]^values[2]^values[3] == 0
            pinned += 1
            refuted += b not in feasible
    print("Bucket restrictions, empty buckets, retained hard-row comparisons:", pinned, refuted, repaired)


if __name__ == "__main__":
    main()
