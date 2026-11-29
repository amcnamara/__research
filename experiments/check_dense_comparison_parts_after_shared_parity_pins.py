"""Rank excess and the concentration of dense small parts after common linear pins."""

from readout_frontier import basis_insert


def mask_ranks(columns):
    ranks = [0]
    for subset in range(1, 1 << len(columns)):
        echelon = {}
        for i, a in enumerate(columns):
            if subset & (1 << i):
                basis_insert(echelon, a)
        ranks.append(len(echelon))
    return ranks


def partitions(n):
    parts = []
    def visit(i):
        if i == n:
            yield tuple(parts)
            return
        bit = 1 << i
        for j in range(len(parts)):
            parts[j] |= bit
            yield from visit(i+1)
            parts[j] ^= bit
        parts.append(bit)
        yield from visit(i+1)
        parts.pop()
    yield from visit(0)


def controls():
    checks = 0
    for n in (5, 6, 7):
        all_parts = list(partitions(n))
        # One circuit of length n, and a free representation on the same labels.
        for columns in ([1 << i for i in range(n)],
                        [1 << i for i in range(n-1)] + [(1 << (n-1))-1]):
            radius = n if n == max(columns).bit_length() else n-1
            for pin in range(1 << max(columns).bit_length()):
                g = int(bool(pin))
                lead = 1 << max(0, pin.bit_length()-1)
                projected = [a ^ (pin if a & lead else 0) for a in columns]
                ranks = mask_ranks(projected)
                for parts in all_parts:
                    excess = sum(ranks[part] for part in parts) - ranks[-1]
                    assert excess >= 0
                    for d in (2, 4, 16):
                        small = large = 0
                        for part in parts:
                            size = part.bit_count()
                            if size >= d*ranks[part]:
                                if size <= radius:
                                    small += size
                                else:
                                    large += size
                        if 2*d*g <= (d-1)*radius:
                            assert (d-1)*small <= d*g
                            assert (d-1)*(n-large-d*(ranks[-1]+excess)) <= d*g
                        checks += 1
    # Without sufficient local independence, a rank-two pin space can
    # collapse every one of its three nonzero Fano points to loops.
    assert sum((a & ~3) == 0 for a in range(1, 8)) == 3
    assert 15*3 > 16*2
    return checks


def graph_price_checks():
    degree = 3571320
    checks = 0
    for exponent in (2048, 4096, 8192):
        lift = degree << exponent
        b = lift // (100*degree)**64 // 20
        for m in (1, 1 << (exponent//4)):
            p = m*lift
            n = 60*p//degree
            labelled = 19*p
            g = labelled.bit_length()
            length = 2*labelled.bit_length()+1
            assert 8*g < b and b//length > 2*g
            for excess in (0, g, labelled//10000):
                lower = labelled - 16*(n+excess) - (16*g+14)//15
                assert 1000*lower > 998*labelled
                checks += 1
    return checks


if __name__ == "__main__":
    print("Labelled partition, pin and density comparisons", controls())
    print("Original scales and excess budgets", graph_price_checks())
