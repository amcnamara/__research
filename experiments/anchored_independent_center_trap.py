"""Signed-row checks of the anchored directed expander with pinned arc subdivisions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from sampler_cut_mixtures import mgg_edges


def fails(row, bits):
    return all(bits[abs(v)] != (v > 0) for v in row)


def core_arcs(side):
    # The second affine generator sends every even x bijectively to odd x on its lane.
    arcs = [(u+1, v+1) for u, v in mgg_edges(side)]
    matching = [(1+side*x+y, 1+side*((x+2*y+1) % side)+y)
                for x in range(0, side, 2) for y in range(side)]
    return arcs, matching


def subdivide(n, arcs, selected, old_rows):
    removed = Counter(selected)
    rows = []
    for u, v in arcs:
        if removed[u, v]:
            removed[u, v] -= 1
        else:
            rows.append((-u, v))
    assert not any(removed.values())
    for z, (u, v) in enumerate(selected, n+1):
        rows.extend(((-u, z), (-z, v), (z,)))
    shift = n+len(selected)
    rows.extend(tuple(shift+v if v > 0 else -shift+v for v in row) for row in old_rows)
    # The positive proxy makes this link true at every extended witness.
    # The negative old literal makes it true at the all-zero center seed.
    rows.append((n+1, -(shift+1)))
    return rows


def expected_loss_eighths(row, bits):
    if any(-v in row for v in row):
        return 0
    if any(abs(v) in bits and bits[abs(v)] == (v > 0) for v in row):
        return 0
    missing = {abs(v) for v in row if abs(v) not in bits}
    return 8 >> len(missing)


def zero_gauge(rows):
    touched = defaultdict(list)
    for row in rows:
        for v in {abs(v) for v in row}:
            touched[v].append(row)
    bits = {}
    initial = sum(expected_loss_eighths(row, bits) for row in rows)
    for v, incident in sorted(touched.items()):
        scores = []
        for value in range(2):
            bits[v] = value
            scores.append(sum(expected_loss_eighths(row, bits) for row in incident))
        bits[v] = int(scores[1] > scores[0])
    zero_loss = sum(fails(row, bits) for row in rows)
    assert 8*zero_loss >= initial >= len(rows)
    signed = [tuple(-v if bits[abs(v)] else v for v in row) for row in rows]
    assert zero_loss == sum(all(v > 0 for v in row) for row in signed)
    # With every first-copy port pinned to one, the best center agrees at each port.
    ones_loss = sum(all(v < 0 for v in row) for row in signed)
    w = sum(map(len, rows))
    return bits, signed, ones_loss, w


def printed_checks(side):
    n = side**2
    arcs, matching = core_arcs(side)
    assert Counter(u for u, _ in arcs) == Counter(v for _, v in arcs)
    assert len({v for edge in matching for v in edge}) == n
    assert not Counter(matching)-Counter(arcs)
    fields = n//64
    selected = matching[:fields]
    # Both signs occur on the old unit's variable after adding the binary connector.
    old = [(1,)]
    rows = subdivide(n, arcs, selected, old)
    assert len(rows) == len(arcs)+2*fields+len(old)+1 <= 5*n
    degree = Counter(abs(v) for row in rows for v in row)
    assert max(degree.values()) <= 8
    after = Counter((-u, v) for u, v in matching[fields:])
    assert not after-Counter(rows)
    assert sum(after.values()) == n//2-fields
    gauge, signed, first_loss, weight = zero_gauge(rows)
    assert weight-first_loss >= fields+len(old)
    witness = {v: 1^b for v, b in gauge.items()}
    seed = dict(gauge)
    assert not any(fails(row, witness) for row in signed)
    assert sum(fails(row, seed) for row in signed) == fields+1
    return len(rows), sum(after.values())


def exhaustive_surrogate():
    # A directed eight-cycle with a reverse arc on every edge. Its cut pays at
    # least two outgoing arcs for a nontrivial set, sufficient for the certified
    # j/5 inequality on this small control. All proxy and old words are retained.
    n = 8
    arcs = [(v, 1+(v-1+s) % n) for v in range(1, n+1) for s in (-1, 1)]
    selected = [(1, 2), (3, 4)]
    old = [(1,)]
    rows = subdivide(n, arcs, selected, old)
    gauge, signed, _, _ = zero_gauge(rows)
    count = 0
    for values in product((0, 1), repeat=n+len(selected)+1):
        bits = dict(enumerate(values, 1))
        j = sum(values[:n])
        cut = sum(bits[u] and not bits[v] for u, v in arcs)
        assert 5*cut >= min(j, n-j)
        head_failures = sum(not bits[v] for _, v in selected)
        loss = sum(fails(row, bits) for row in rows)
        old_loss = int(not values[-1])
        assert loss-old_loss >= max(cut, head_failures, len(selected)-j)
        physical = {v: b ^ gauge[v] for v, b in bits.items()}
        assert loss == sum(fails(row, physical) for row in signed)
        count += 1
    return count


def constants():
    n = 4096  # All following inequalities are homogeneous in this scale.
    f, m0 = n//64, n//4096
    m_cap = 5*n
    gs_cap = Fraction(m_cap, 100000)
    assert gs_cap < Fraction(f, 6)
    shell_excess = Fraction(n, 40)-f-m0
    assert shell_excess > Fraction(n, 128)
    assert 28*m_cap == 140*n
    # A retained matching has at least one frozen endpoint per edge under an
    # independent-set update. A direct jump from below n/8 to above 7n/8 would
    # require strictly more than 3n/4 changes among the original core centers.
    assert n-(n//2-f) < 3*n//4
    shell = {j for j in range(n+1) if n <= 8*j <= 7*n}
    limit = n//2+f
    crossing = 0
    for j in range(n//8):
        reachable_after_crossing = range(n//8, j+limit+1)
        assert all(k in shell for k in reachable_after_crossing)
        crossing += len(reachable_after_crossing)
    return crossing


if __name__ == "__main__":
    sizes = [printed_checks(side) for side in (64, 72)]
    print(f"{exhaustive_surrogate()} signed core/proxy/old words; "
          f"printed clause counts and retained matchings {sizes}.")
    print(f"{constants()} first crossing distances and all rational shell and gap comparisons verified.")
