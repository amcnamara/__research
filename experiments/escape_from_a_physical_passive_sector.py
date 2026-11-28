"""Finite checks for stationary escape from an exact physical passive-sector sample."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges
from signed_expander_passive_escape import matrix_product, regular_double, tiny_ring


BITS = (0, 1)


def add(tables):
    return [[sum(t[i][j] for t in tables) for j in range(3)] for i in range(3)]


def literal_sector():
    ordinary = [mul(private(c), bridge(1)) for c in BITS]
    probe = [mul(private(c, probe=True), bridge(1, demand=1)) for c in BITS]
    lam = F(15*A+3, 15*A+5)
    t = 2*lam/(1+lam**2)
    rho = F(W+2, W-1)
    edges = mgg_edges(2)
    full, isolated = {}, {}
    for tau in product(BITS, repeat=4):
        equality = [c for i, j in edges for c in (int(not tau[i] or tau[j]), int(not tau[j] or tau[i]))]
        cut = sum(tau[i] != tau[j] for i, j in edges)
        rewards = [add([ordinary[int(a or not y)] for y in BITS]) for a in tau]
        suffix = matrix_product(rewards+[ordinary[c] for c in equality]+[probe[tau[0]]])
        for x in range(4):
            a, b = x & 1, x >> 1
            gate_tables = [add([matrix_product(ordinary[c] for c in packet(v, g, u, w)) for g in BITS])
                           for v, u, w in ((tau[2], a, b), (tau[3], 1-a, 1-b))]
            full[tau, x] = trace_chain([ordinary[int(tau[0] or not a)], ordinary[int(tau[1] or not b)],
                                        *gate_tables, suffix])
            pins = a*(1-tau[0])+b*(1-tau[1])
            wall = tau[2+a] if a == b else 0
            isolated[tau, x] = (1+lam)*(1+lam**2)*lam**(cut+pins)*t**wall
            isolated[tau, x] *= 2**sum(tau)*(1+lam)**(4-sum(tau))
    phases, microscopic = tiny_ring()
    phase = lambda tau: int(sum(tau) > 2)
    tested = 0
    for x in range(4):
        for b in BITS:
            hom = (b,)*4
            assert sum(w for (tau, raw), w in full.items() if raw == x and phase(tau) == b) == phases[x][b]
            for tau in product(BITS, repeat=4):
                changed = sum(a != b for a in tau)
                distortion = rho**(2*(7+2*8)*changed)
                relative = F(full[tau, x], full[hom, x])
                ideal = isolated[tau, x]/isolated[hom, x]
                assert ideal/distortion <= relative <= ideal*distortion
                tested += 1
            for y in range(4):
                flips = (x ^ y).bit_count()
                # One two-direction source edge and one pin per changed vertex.
                bound = rho**(2*11*flips)
                rel = F(full[hom, x], full[hom, y])/(isolated[hom, x]/isolated[hom, y])
                assert 1/bound <= rel <= bound
                tested += 1
    return phases, microscopic, tested


def stationary_sector(phases):
    weight = [sum(row) for row in phases]
    passive = [row[0] for row in phases]
    z0 = sum(passive)
    start = [F(v, z0) for v in passive]
    current = start.copy()
    inflation = F(1)
    visits_by_word = [F(0)]*4
    prefix_sum = F(0)
    events = 0
    for time in range(16):
        prefix_sum += inflation
        visits_by_word = [a+b for a, b in zip(visits_by_word, current)]
        assert max(current) <= max(start)*inflation
        assert max(visits_by_word) <= max(start)*prefix_sum
        for mask in range(16):
            occupied = sum(a for x, a in enumerate(current) if mask >> x & 1)
            shell = sum(w for x, w in enumerate(weight) if mask >> x & 1)
            assert occupied <= F(shell, z0)
            events += 1
        flip = (1, 3, 2)[time % 3]
        nxt = [F(0)]*4
        column_sums = [F(0)]*4
        for x in range(4):
            cell = (x, x ^ flip)
            for y in cell:
                transition = F(weight[y], sum(weight[z] for z in cell))
                nxt[y] += current[x]*transition
                column_sums[y] += transition
        inflation *= max(column_sums)
        assert sum(nxt) == 1
        current = nxt
    incoming = 0
    # The guard is symmetric on each involution cell even if its inner
    # threshold selects just one endpoint.
    for flip in (1, 2, 3):
        for x in range(4):
            y = x ^ flip
            guarded = min(x.bit_count(), y.bit_count()) == 0
            fwd = min(F(1), F(weight[y], weight[x])) if guarded else F(0)
            rev = min(F(1), F(weight[x], weight[y])) if guarded else F(0)
            assert weight[x]*fwd == weight[y]*rev
    for mapping in product(range(4), repeat=4):
        for target in range(4):
            supply = sum(start[x] for x in range(4) if mapping[x] == target)
            assert supply <= mapping.count(target)*max(start)
            incoming += 1
    return events, incoming


def graph_cuts(side):
    n, edges = regular_double(side)
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    assert all(len(a) == 9 for a in neighbors)
    old = cut = checked = 0
    for index in range(1, 1 << n):
        word = index ^ (index >> 1)
        i = (old ^ word).bit_length()-1
        previously = (old >> i) & 1
        previously_crossing = sum(((old >> j) & 1) != previously for j in neighbors[i])
        cut += 9-2*previously_crossing
        if 0 < word.bit_count() <= n//2:
            assert cut >= 2 and 5*cut >= 2*word.bit_count()
            checked += 1
        old = word
    return checked


def budgets():
    lam = F(1, 2**96)
    t = 2*lam/(1+lam**2)
    # Rational checks avoid rounding the noninteger expansion exponent.
    assert F(65, 64)**32 < 2
    assert 6*lam**5*11 <= lam/2048
    assert (2*81*32)**5*t**2 < 1
    coefficient = 4*81**3*32**4+2*81**4*32**5
    assert coefficient < 2**52
    assert 2**52*t**2 <= lam/2048
    assert 2**54*lam <= F(1, 2048)
    tested = 0
    for n in (32, 64, 96, 128, 192, 256):
        selectors = (isqrt(10*n-1)+1)**2
        assert 10*n <= selectors <= 11*n
        for ell in (96, 144, 256):
            # Sum the unnormalized binomial tail at lambda=2^(-ell)
            # over a common denominator, retaining the chart inflation.
            terms = [comb(n, j) << (ell*(n-j)) for j in range(n+1)]
            outside = sum(terms[n//ell+1:])
            inner_tail = sum(terms[n//32:])
            reverse = sum(terms[n//2-n//ell:])
            assert outside << (11*n//16+7*n//32) <= 1 << (ell*n)
            assert inner_tail << (11*n//16+21*n//16) <= 1 << (ell*n)
            assert reverse << (11*n//16+2*selectors+9*n) <= 1 << (ell*n)
            for j in range(n//ell+1):
                loss = 9*(n//2-j)
                assert selectors-(ell-1)*loss < 0
                assert 15*selectors-16*ell*9*j >= 6*n
            tested += 1
    return tested


if __name__ == "__main__":
    phases, micro, ratios = literal_sector()
    visits, incoming = stationary_sector(phases)
    cuts = graph_cuts(2)+graph_cuts(3)
    cases = budgets()
    print(f"Summed {micro:,} microscopic configurations and checked {ratios} integrated ratios.")
    print(f"Verified {visits} exact stationary event bounds and {incoming:,} incoming-set bounds.")
    print(f"Checked {cuts:,} nonempty raw minority cuts and {cases} shell parameter cases.")
