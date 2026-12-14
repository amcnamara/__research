"""Construct a public coefficient list, then withhold the hidden coordinates."""
from itertools import combinations
from random import Random

from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bounded_word, combine, multiply, on_cubics, point, recover, values,
)


def scramble(rows, rng):
    out = list(rows)
    for _ in range(3):
        rng.shuffle(out)
        for i in range(1, len(out)):
            out[i] ^= out[rng.randrange(i)]
    return out


def hidden(n, active, seed):
    rng = Random(seed)
    pairs = list(combinations(range(n), 2))
    triples = list(combinations(range(n), 3))
    N = 3+n+len(pairs)+9*len(triples)
    linear = scramble([1 << (j+1) for j in range(N)], rng)
    coordinates = [x | rng.getrandbits(1) for x in linear]
    a, b, r = coordinates[:3]
    x = coordinates[3:3+n]
    old = [a]+x+coordinates[3+n:3+n+len(pairs)+len(triples)]
    z = dict(zip([()]+[(i,) for i in range(n)]+pairs+triples, old, strict=True))
    rows = [multiply(N, a, b)^1, multiply(N, a, r)]
    rows.extend(multiply(N, x[i], x[j])^z[i,j] for i,j in pairs)
    rows.extend(multiply(N, z[i,j], x[k])^z[i,j,k] for i,j,k in triples)
    rows.extend(multiply(N, r, v) for v in old[1:])
    for k, w in enumerate(coordinates[-8*len(triples):]):
        t, m = divmod(k, 8)
        f = multiply(N, r, w)
        if k in active:
            for e in range(8):
                if e & m == m:
                    f ^= z[tuple(j for i, j in enumerate(triples[t]) if e >> i & 1)]
        rows.append(f)
    return N, scramble(rows, rng), coordinates


def truth(n, old):
    return sum(1 << (8*j + sum(((old >> i) & 1) << k for k, i in enumerate(t)))
               for j, t in enumerate(combinations(range(n), 3)))


def mark(n, head):
    active = {head, 9, 10, 11, 13, 15, 22, 26, 29}
    # Embed exactly the old slots on {0,...,3} and force each further bit to zero.
    sites = list(combinations(range(n), 3))
    small = list(combinations(range(4), 3))
    return {8*sites.index(small[j//8])+j%8 for j in active} | {
        8*sites.index((0, 1, i))+m for m in range(4, 8) for i in range(4, n)}


def test(n, active, seed, verbose=False):
    N, rows, variables = hidden(n, active, seed)
    chart = recover(N, rows)
    assert chart.center == variables[2] >> 1 and chart.offset == variables[2] & 1
    assert chart.stats["slack"] == 8*len(list(combinations(range(n), 3)))
    masks, tests = chart.cubics()
    assert len(Span(tests).basis) == len(tests)
    left = Span([variables[3+i] >> 1 for i in range(n)] + [chart.center])
    assert all(left.residue(x) == 0 for x in chart.variables)
    enabled = sum(1 << j for j in active)
    samples, accepted, readings = {}, [], []
    layer = chart.layers[1]
    slack = [combine(layer.directions, v) for v in layer.image.null]
    for t in range(1 << n):
        w = chart.complete(t)
        assert chart.project(w) == t
        old = (values(variables, (w << 1) | 1) >> 3) & ((1 << n)-1)
        assert old not in samples
        samples[old] = t
        truth_row = truth(n, old)
        observed = values(tests, on_cubics(masks, t))
        assert bool(observed) == bool(truth_row & enabled)
        assert bool(values(rows, point(N, w))) == bool(observed)
        readings.append((t, truth_row, observed))
        if not observed:
            assert chart.lift(t) == w
            accepted.append(old)
    # The entire projected equation span must agree, not only its zero set.
    old_vectors = [sum(((truth_row >> j) & 1) << t for t, truth_row, _ in readings)
                   for j in active]
    basis = Span(old_vectors)
    assert len(basis.basis) == len(tests)
    for j in range(len(tests)):
        assert not basis.residue(sum(((v >> j) & 1) << t for t, _, v in readings))
    # Check every single free direction independently of the old acceptance.
    ref = chart.complete(0)
    test_bits = values(rows, point(N, ref))
    for z in slack:
        assert chart.project(z) == 0
        assert values(rows, point(N, ref ^ z)) == test_bits
    status, word, cost = bounded_word(chart, 16)
    if status != "OPEN":
        assert bool(accepted) == (status == "YES")
        if word is not None:
            assert not values(rows, point(N, word))
    if verbose:
        print("system", n, N, len(rows), "center", chart.offset, "slices", chart.stats["sizes"],
              "layers", chart.stats["layers"], "free", len(slack), "projected points",
              len(accepted), status, cost, "sample", word if N < 50 else bool(word))
    return chart, rows, sorted(accepted), word


def compare(n, seed):
    results = [test(n, mark(n, head), seed, True) for head in (0, 8)]
    no, yes = results
    # The indexed polar tuple, Jacobian ranks and activation dimensions agree.
    N = no[0].N
    assert all((a^b) >> (N+1) == 0 for a, b in zip(no[1], yes[1], strict=True))
    assert no[0].variables == yes[0].variables
    assert no[0].stats == yes[0].stats
    assert no[2] == [] and no[3] is None
    assert yes[2] == [8] and yes[3] is not None
    for chart, _, _, _ in results:
        _, U = chart.cubics()
        assert Span(U).residue(1)
    if n == 4 and seed == 473:
        assert yes[0].project(yes[3]) == 6 and yes[3] == 7671986


if __name__ == "__main__":
    for pattern in range(256):
        active = {k for k in range(8) if pattern >> k & 1}
        _, _, zeros, _ = test(3, active, 777+pattern)
        assert zeros == [k for k in range(8) if k not in active]
    print("three bits", 256, "activation patterns", 2048, "point checks")
    for n, seed in ((4,473), (4,91), (5,16), (6,171), (7,35)):
        compare(n, seed)
    control, _, points, _ = test(5, {1}, 1917, True)
    assert len(points) == 28 and bounded_word(control, 16) == ("OPEN", None, 32)
