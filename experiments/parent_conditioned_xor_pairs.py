"""Paired-XOR tail gates, pinned selector interactions, and their literal layout."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod

from clamped_raw_word_gap import gate_violations
from interior_selector_marginal import IDENTITY, bridge, mul, private, trace_chain
from sampler_local_views import bit, mgg_edges
from three_rates_in_a_physical_xor_block import BITS, ROWS, gate_controls


def scalar_pair(parent, marked, penalty, excess):
    table = []
    for outputs in ROWS:
        weight = 1
        for row in ROWS:
            local = 0
            for gates in ROWS:
                controls = [gate_controls(parent, o, row, g) for o, g in zip(outputs, gates)]
                false = sum(cs.count(0) for cs in controls)
                grouped = row == marked and all(not cs[-1] for cs in controls)
                local += penalty**false * (1+excess if grouped else 1)
            weight *= local
        table.append(weight)
    return [w/sum(table) for w in table]


def mark_checks():
    count = 0
    for t, excess in product((F(1, 9), F(2, 11)), (F(1, 7), F(3, 8))):
        p = 2*t/(1+t)**2
        a, b = t*t/(1+t*t), F(1, 2)
        expected = excess*(p*(1-p)*(b-a))**2/(1+excess*((1-p)*a+p*b)**2)**2
        for parent, marked in product(ROWS, repeat=2):
            w, x, y, z = scalar_pair(parent, marked, t, excess)
            assert w*z-x*y == (expected if marked == parent else 0)
            count += 1
    return count


def geometry(blocks):
    need = 121*blocks+1
    side = isqrt(need-1)+1
    n = side**2
    assert need <= n <= 16*96*blocks
    edges = {tuple(sorted(e)) for e in mgg_edges(side)}
    chains = []
    for y in range(side):
        step = min((2*y, 2*y+1), key=lambda delta: gcd(side, delta))
        components = gcd(side, step)
        length = side//components
        assert length**2 >= side
        for start in range(components):
            cycle = [((start+j*step) % side)*side+y for j in range(length)]
            assert len(set(cycle)) == length
            for j in range(0, length-5, 6):
                chains.append(cycle[j:j+6])
    pairs = chains[:12*blocks]
    assert len(pairs) == 12*blocks
    occupied = set()
    for chain in pairs:
        # In each consecutive triple the middle slot is a pin, the two
        # ends are its two even-parent gate selectors.
        assert all(tuple(sorted(e)) in edges for e in zip(chain, chain[1:]))
        assert not occupied.intersection(chain)
        occupied.update(chain)
    return len(pairs)


def packet_checks():
    count = 0
    for t in (F(1, 3), F(1, 16)):
        wall = 2*t/(1+t*t)
        common = (1+t)**3*(1+t*t)
        for parent, gates, pin, o in product(ROWS, product(BITS, repeat=4), BITS, BITS):
            value = t**((1-pin)*o)
            for row, sel in zip(ROWS, gates):
                literals = (int(o != (1 ^ row[0] ^ row[1])), int(parent[0] != row[0]), int(parent[1] != row[1]))
                value *= sum(t**gate_violations(sel, literals, g) for g in BITS)
            assert value == common*t**((1-pin)*o)*wall**(gates[ROWS.index(parent)]*(o != (parent[0]^parent[1])))
            count += 1
    return count


def isolated_correlations():
    edge_tests = pairs = 0
    for t, coupling, old_parity, observed, boundary in product((F(1, 3), F(1, 9)), (1, 2), BITS, BITS, BITS):
        wall = 2*t/(1+t*t)
        edges = tuple((i, i+1) for i in range(7))
        weights = {}
        output = [F(0)]*4
        pins = [F(0)]*4
        def scores(s, g, parity):
            return [t**((1-s)*o)*wall**(g*(o != parity)) for o in BITS]
        for state in range(256):
            v = [bit(state, j) for j in range(8)]
            base = t**(coupling*(sum(v[i]^v[j] for i, j in edges)+(v[0]^boundary)))
            base *= prod(1+t**(1-s) for s in v)
            base *= sum(scores(v[6], v[7], 0))*scores(v[2], v[5], old_parity)[observed]
            l = scores(v[0], v[1], 1)
            r = scores(v[3], v[4], 1)
            weights[state] = base*sum(l)*sum(r)
            pins[2*v[0]+v[3]] += weights[state]
            for u, w in ROWS:
                output[2*u+w] += base*l[u]*r[w]
        for i, j in edges:
            for st in range(256):
                if st & ((1 << i) | (1 << j)):
                    continue
                w00 = weights[st]
                w10, w01 = weights[st | 1 << i], weights[st | 1 << j]
                w11 = weights[st | 1 << i | 1 << j]
                assert w00*w11 >= t**(-2*coupling)*w10*w01/2
                edge_tests += 1
        bare = [[sum(scores(s, g, 0)) for g in BITS] for s in BITS]
        assert bare[0][0]*bare[1][1] < bare[0][1]*bare[1][0]
        p00, p01, p10, p11 = [w/sum(pins) for w in pins]
        pcov = p00*p11-p01*p10
        floor = t**(8*coupling+2)/8
        assert pcov >= (floor**3/4)**3*(floor/(1+floor))**2
        p00, p01, p10, p11 = [w/sum(output) for w in output]
        assert p00*p11-p01*p10 >= (t/8)**2*pcov > 0
        pairs += 1
    return edge_tests, pairs


def literal_marked_pair(spacer, parent):
    # Two copies, two repetitions of every clause, one true edge between
    # units and a true probe with the sole exceptional outgoing connector.
    letters = [mul(private(c), bridge(spacer)) for c in BITS]
    unit = [mul(m, letters[1]) for m in letters]
    probe = mul(private(1, probe=True), bridge(spacer, demand=1))
    weights = []
    for outs in ROWS:
        packet = IDENTITY
        for row in ROWS:
            options = []
            for gates in ROWS:
                local = IDENTITY
                tails = []
                for o, g in zip(outs, gates):
                    cs = gate_controls(parent, o, row, g)
                    for j, c in enumerate(cs):
                        local = mul(local, unit[c])
                        if j==4 and row == parent:
                            tails.append(c)
                        else:
                            local = mul(local, unit[c])
                if tails:
                    local = mul(local, mul(mul(letters[tails[0]], letters[tails[1]]), letters[1]))
                options.append(local)
            summed = [[sum(m[i][j] for m in options) for j in range(3)] for i in range(3)]
            packet = mul(packet, summed)
        weights.append(trace_chain([packet, probe]))
    w, x, y, z = weights
    assert w*z > x*y
    return F(w*z-x*y, sum(weights)**2)


if __name__ == "__main__":
    print(f"Checked {mark_checks()} grouped scalar determinants and {packet_checks()} literal selector/packet weights.")
    layouts = sum(geometry(k) for k in (1, 7, 43, 192))
    print(f"Verified {layouts:,} disjoint six-slot paths in four legal square allocations.")
    edges, pairs = isolated_correlations()
    print(f"Checked {edges:,} conditional edge odds and {pairs} exact pin and odd-write covariance bounds.")
    for spacer in (1, 2):
        values = [float(literal_marked_pair(spacer, parent)) for parent in ROWS]
        print(f"K={spacer}: four literal clamped determinants range from {min(values):.5g} to {max(values):.5g}.")
