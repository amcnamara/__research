"""Spin and bond enumeration for signed cluster recoloring on a chain of triangles."""

from fractions import Fraction


def wall_words(blocks, signs):
    edges = []
    for block in range(blocks):
        first = 3 * block
        edges.extend([(first, first + 1), (first + 1, first + 2), (first + 2, first)])
    edges.extend((3 * block - 1, 3 * block) for block in range(1, blocks))
    return [
        signs ^ sum((((word >> a) ^ (word >> b)) & 1) << i for i, (a, b) in enumerate(edges))
        for word in range(1 << (3 * blocks))
    ]


def direct_spin_rows(blocks, walls, t):
    """Sum the probabilities of actual retained subsets, then uniform compatible spins."""
    edge_count = 4 * blocks - 1
    spin_count = len(walls)
    full_set = (1 << edge_count) - 1
    compatible = [[i for i, w in enumerate(walls) if not w & retained]
                  for retained in range(full_set + 1)]
    a, b = t.numerator, t.denominator
    denominator = spin_count * b ** edge_count
    rows = []
    for old in walls:
        eligible = full_set ^ old
        retained = eligible
        row = [0] * spin_count
        while True:
            weight = ((b - a) ** retained.bit_count() * a ** (eligible ^ retained).bit_count()
                      * b ** old.bit_count())
            outputs = compatible[retained]
            assert spin_count % len(outputs) == 0
            atom = weight * (spin_count // len(outputs))
            for i in outputs:
                row[i] += atom
            if retained == 0:
                break
            retained = (retained - 1) & eligible
        assert sum(row) == denominator
        rows.append(row)
    return denominator, rows


def triangle_entry(old, new, t):
    if old == 7:
        return Fraction(1, 4)
    u = t / 2
    if new == 7:
        return u ** 2
    if new == old:
        return (1 - u) ** 2
    return u * (1 - u)


def product_entry(blocks, old, new, t):
    weight = Fraction(1, 2)  # the global spin lift
    for block in range(blocks):
        weight *= triangle_entry((old >> (3 * block)) & 7, (new >> (3 * block)) & 7, t)
    for edge in range(3 * blocks, 4 * blocks - 1):
        birth = Fraction(1, 2) if (old >> edge) & 1 else t / 2
        weight *= birth if (new >> edge) & 1 else 1 - birth
    return weight


def moment(blocks, t, steps, uniform_ground=False):
    alpha = (1 - t) / 2
    beta = (1 - t) * (1 - t / 2)
    gamma = (1 - t ** 2) / 4
    r = 1 / (3 + t ** 2)
    d = t ** 2 * r
    triple = d * (1 - gamma ** steps)
    mean = (1 - triple) / 3
    location = Fraction(0) if uniform_ground else beta ** steps
    same = mean + 2 * location / 3
    other = mean - location / 3
    triangle = r ** 2 / same + 2 * r ** 2 / other + d ** 2 / triple
    p = t / (1 + t)
    bridge_one = p * (1 - alpha ** steps)
    bridge = 1 + (p - bridge_one) ** 2 / (bridge_one * (1 - bridge_one))
    return triangle ** blocks * bridge ** (blocks - 1)


def check(blocks, signs, t):
    walls = wall_words(blocks, signs)
    denom, rows = direct_spin_rows(blocks, walls, t)
    for old, row in zip(walls, rows):
        for new, observed in zip(walls, row):
            assert product_entry(blocks, old, new, t) * denom == observed
    weights = [t ** w.bit_count() for w in walls]
    z = sum(weights)
    ground = [i for i, w in enumerate(walls) if w.bit_count() == blocks]
    assert len(ground) == 2 * 3 ** blocks
    for uniform in (False, True):
        initial = ground if uniform else [ground[-1]]
        counts = [int(i in initial) for i in range(len(walls))]
        for s in range(1, 6):
            counts = [sum(count * entry for count, entry in zip(counts, column))
                      for column in zip(*rows)]
            total = len(initial) * denom ** s
            assert sum(counts) == total
            observed = sum(weight ** 2 / count for weight, count in zip(weights, counts)) * total / z ** 2
            assert observed == moment(blocks, t, s, uniform)
    return len(walls) ** 2


def main():
    entries = 0
    for blocks in (1, 2):
        one_negative_per_triangle = sum(1 << (3 * i) for i in range(blocks))
        all_edges_negative = (1 << (4 * blocks - 1)) - 1
        layouts = (one_negative_per_triangle, all_edges_negative)
        for signs in layouts:
            for t in (Fraction(1, 10), Fraction(1, 3), Fraction(4, 5)):
                entries += check(blocks, signs, t)
    print(f"Verified {entries:,} full spin transitions, and 120 reverse moments from direct matrix iteration.")
    for uniform in (False, True):
        moments = [float(moment(32, Fraction(1, 3), s, uniform)) for s in range(1, 6)]
        print(f"32 triangles, uniform_ground={uniform}  " + ", ".join(f"{c:.9g}" for c in moments))


if __name__ == "__main__":
    main()
