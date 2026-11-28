"""Exact local views of XOR-shared secrets with complete-graph syndrome flows."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def parity(x):
    return x.bit_count() % 2


def graph(n):
    edges = list(combinations(range(n), 2))
    rows = [sum(1 << j for j, edge in enumerate(edges) if v in edge) for v in range(n)]
    return edges, rows


def syndrome(flow, rows):
    return sum(parity(flow & row) << i for i, row in enumerate(rows))


def submasks(mask):
    value = mask
    while True:
        yield value
        if not value:
            break
        value = (value - 1) & mask


def normalized(counts):
    total = sum(counts.values())
    return {x: Q(v, total) for x, v in counts.items() if v}


def small_flows():
    checked = odd_checks = 0
    for n in (3, 4, 5):
        edges, rows = graph(n)
        by_charge = {}
        for flow in range(1 << len(edges)):
            by_charge.setdefault(syndrome(flow, rows), []).append(flow)
        assert set(by_charge) == {b for b in range(1 << n) if not parity(b)}
        for paid in range((1 << n)-1):
            stars = 0
            for i, row in enumerate(rows):
                if paid >> i & 1:
                    stars |= row
            free_vertices = n-paid.bit_count()
            free_dim = comb(free_vertices, 2)-free_vertices+1
            local = {}
            for view in submasks(stars):
                s = syndrome(view, rows) & paid
                local.setdefault(s, set()).add(view)
            for charge in range(1 << n):
                allowed = local[charge & paid]
                if charge in by_charge:
                    counts = Counter(f & stars for f in by_charge[charge])
                    assert set(counts) == allowed and set(counts.values()) == {1 << free_dim}
                    checked += 1
                elif paid:
                    # Nested restrictions still agree for an odd (globally impossible) charge.
                    smaller = paid & (paid-1)
                    small_stars = 0
                    for i, row in enumerate(rows):
                        if smaller >> i & 1:
                            small_stars |= row
                    projected = Counter(v & small_stars for v in allowed)
                    expected = {v for v in submasks(small_stars) if (syndrome(v, rows) ^ charge) & smaller == 0}
                    assert set(projected) == expected and len(set(projected.values())) == 1
                    odd_checks += 1
    return checked, odd_checks


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    for i in sorted(pivots):
        for j in sorted(p for p in pivots if p > i):
            if pivots[j] >> i & 1:
                pivots[j] ^= pivots[i]
    return tuple(pivots[i] for i in sorted(pivots, reverse=True))


def remainder(v, directions):
    for d in directions:
        if v >> (d.bit_length()-1) & 1:
            v ^= d
    return v


def local_kernel(equations, columns):
    # Gaussian elimination on the local constraints, independent of the
    # full triangle-cycle basis used for the actual global flow.
    pivots = basis(equations)
    leading = {p.bit_length()-1 for p in pivots}
    return [1 << j | sum(1 << (p.bit_length()-1) for p in pivots if p >> j & 1)
            for j in columns if j not in leading]


def charges(k, ax, by):
    return sum(((ax >> i & 1) & (by >> j & 1)) << (k*i+j)
               for i in range(k) for j in range(k))


def tree_flow(charge, n, address):
    assert not parity(charge)
    return sum(1 << address[0,v] for v in range(1, n) if charge >> v & 1)


def three_star_controls():
    # XY=0, with four shares per input and one term node per product.
    k = 4
    n = k*k
    edges, rows = graph(n)
    address = {edge: i for i, edge in enumerate(edges)}
    cycles = [sum(1 << address[p] for p in ((0, i), (0, j), (i, j)))
              for i, j in combinations(range(1, n), 2)]
    assert len(basis(cycles)) == len(edges)-n+1 and all(syndrome(c, rows) == 0 for c in cycles)
    secrets = ((0, 0), (0, 1), (1, 0))
    views = []
    histograms = None
    for paid in [(0, 5, 10), (0, 1, 5)]:
        star = rows[paid[0]] | rows[paid[1]] | rows[paid[2]]
        actual_space = basis(c & star for c in cycles)
        local_space = basis(local_kernel([rows[v] for v in paid], [j for j in range(len(edges)) if star >> j & 1]))
        assert actual_space == local_space and len(actual_space) == 39
        assert len(cycles)-len(actual_space) == 66
        xs, ys = sorted({v//k for v in paid}), sorted({v % k for v in paid})
        expected = {}
        for sx, sy in secrets:
            fibers = Counter()
            wires = Counter()
            for x, y in product(range(1 << k), repeat=2):
                if (parity(x), parity(y)) != (sx, sy):
                    continue
                c = charges(k, x, y)
                base = tree_flow(c, n, address)
                assert syndrome(base, rows) == c
                public = (tuple(x >> j & 1 for j in xs), tuple(y >> j & 1 for j in ys))
                rep = remainder(base & star, actual_space)
                # Construct a local solution directly: route each paid charge
                # to one fixed unpaid vertex; retain no unpaid equation.
                outside = next(v for v in range(n) if v not in paid)
                local = sum(1 << address[tuple(sorted((outside, v)))] for v in paid if c >> v & 1)
                assert remainder(local, local_space) == rep
                fibers[public, rep] += 1
                if paid == (0, 1, 5):
                    # The XOR chains at 0 and 1 leave their common edge last.
                    # The third queried private bit is node 5's AND gate.
                    link = 1 << address[0,1]
                    masks = (rows[0] ^ link, rows[1] ^ link)
                    offset = syndrome(base, masks) | ((c >> 5 & 1) << 2)
                    projected = basis(syndrome(cycle, masks) for cycle in cycles)
                    for z in range(1 << len(projected)):
                        measured = offset
                        for i, direction in enumerate(projected):
                            if z >> i & 1:
                                measured ^= direction
                        wires[measured] += 1
            assert sum(fibers.values()) == 64
            if not expected:
                expected = fibers
            assert fibers == expected
            if wires:
                if histograms is None:
                    histograms = normalized(wires)
                assert normalized(wires) == histograms
        views.append(len(expected))
    assert len(histograms) == 8 and len(set(histograms.values())) > 1
    return views, len(actual_space), histograms


def gated_flag(old_bit):
    # Constraints in F2: G(1+X)=0, G(X+old_bit)=0, R_j(1+G)=0.
    # At G=0 choose arbitrary X and force all rewards to zero. At G=1,
    # old_bit=1 permits X=1 and all three rewards; old_bit=0 permits none.
    k, rewards = 4, 3
    def gadget(left, right, linear):
        return [((left, i), (right, j)) for i in range(k) for j in range(k)] + [
            ((left, i),) if linear else () for i in range(k)]
    equations = [gadget(0, 1, True), gadget(0, 1, bool(old_bit))]
    equations += [gadget(j, 0, True) for j in range(2, 2+rewards)]
    counts = Counter()
    share_words = 1 << ((k-1)*(2+rewards))
    extensions = share_words
    for terms in equations:
        t = len(terms)
        extensions <<= comb(t, 2)-t+1
    for secret in product(range(2), repeat=2+rewards):
        gate, decision, *r = secret
        good = not (gate*(1^decision) or gate*(decision^old_bit) or any(v*(1^gate) for v in r))
        # Check the real expanded syndrome parity on independently varied
        # arbitrary share representatives of these secrets.
        for seed in range(8):
            shares = []
            for j, bit in enumerate(secret):
                low = (seed*(2*j+1)+j) % 8
                shares.append(low | ((bit ^ parity(low)) << 3))
            valid = True
            for terms in equations:
                terms_charge = []
                for term in terms:
                    val = int(bool(term))
                    for j, i in term:
                        val &= shares[j] >> i & 1
                    terms_charge.append(val)
                valid &= not (sum(terms_charge) % 2)
            assert valid == good and parity(shares[0]) == gate
        if good:
            counts[gate] += extensions
    active = Q(counts[1], sum(counts.values()))
    parity_mean = Q(counts[0]-counts[1], sum(counts.values()))
    assert active == (Q(4, 5) if old_bit else 0)
    assert parity_mean == (Q(-3, 5) if old_bit else 1)
    return parity_mean


def walsh(a):
    a = list(a)
    span = 1
    while span < len(a):
        for i in range(0, len(a), 2*span):
            for j in range(i, i+span):
                u, v = a[j], a[j+span]
                a[j], a[j+span] = u+v, u-v
        span *= 2
    return a


def query_controls():
    checks = 0
    for k, q in ((4, 1), (6, 2)):
        for panel in range(8):
            weights = [0, 0]
            for word in range(1 << k):
                state = [1]*8  # unnormalized H|0>
                for t in range(q):
                    state = walsh([(-1)**((word >> ((i*3+t+panel) % k) & 1) ^ ((panel >> (i % 3)) & 1))*v
                                   for i, v in enumerate(state)])
                assert sum(v*v for v in state) == 8**(q+1)
                weights[parity(word)] += sum(v*v for i, v in enumerate(state) if (i+panel) % 3 == 0)
            assert weights[0] == weights[1]
            checks += 1
    # Two disjoint two-sign interference tests recover four-share parity.
    for word in range(16):
        sign = [(-1)**(word >> j & 1) for j in range(4)]
        observed = ((sign[0]-sign[1])**2//4) ^ ((sign[2]-sign[3])**2//4)
        assert observed == parity(word)
    return checks


def main():
    counts, odd = small_flows()
    views, dim, histogram = three_star_controls()
    flag = [gated_flag(bit) for bit in (0, 1)]
    circuits = query_controls()
    print(f"Full local-flow projections={counts}; odd-syndrome nested marginals={odd}.")
    print(f"Four shares: distinct three-star views by coset and shares={views}, "
          f"uniform star dimensions={dim}, private three-wire atoms={len(histogram)}.")
    print(f"Gated four-share sign means={flag[0]}, {flag[1]}; bounded-query comparisons={circuits}.")


if __name__ == "__main__":
    main()
