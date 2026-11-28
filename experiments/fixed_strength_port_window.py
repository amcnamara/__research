"""Fixed-contact endpoint encoding, native ternary insertions and the free-copy port weights."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

from interior_selector_marginal import A, W, bridge, mul, private
from one_port_log_odds_sum import BITS, add, full_weight, packet, site, trace, transition
from passive_clause_packet_controls import truths
from sampler_local_views import mgg_edges
from two_block_raw_spin_search import private_ports


def open_old_word(raw, clauses):
    """Cut the ordinary spacer before the probe, keeping its shifted outgoing spacer."""
    sites = [('pin', (v,)) for v in raw]+[('gate', truths(c, raw)) for c in clauses]
    sites += [('idle', ())]*((isqrt(len(sites)-1)+1)**2-len(sites))
    total = [[0]*3 for _ in range(3)]
    for first in BITS:
        prefix = [[[0]*3 for _ in range(3)] for _ in BITS]
        prefix[first] = mul(packet((first,), probe=True), site(*sites[0], first))
        for kind, vals in sites[1:]:
            prefix = [add(*(mul(prefix[t], transition(kind, vals, t, u)) for t in BITS))
                      for u in BITS]
        for last in BITS:
            closing = mul(packet((int(not last or first),)), private(int(not first or last)))
            total = add(total, mul(prefix[last], closing))
    return total


def old_tables():
    one, _ = private_ports([(1, 2, 3)], 3)
    clauses = one+[tuple(i+6 if i > 0 else i-6 for i in row) for row in one]
    result, tested = {}, 0
    for ports in product(BITS, repeat=3):
        table = [[0]*3 for _ in range(3)]
        for free in product(BITS, repeat=9):
            raw = free[:3]+ports+free[3:]
            mat = open_old_word(raw, clauses)
            if not any(free) or all(free):
                assert trace(mul(mat, bridge(1))) == full_weight(raw, clauses, True)
            table = add(table, mat)
            tested += 1
        result[ports] = table
    return result, tested


def flip(bits, indices):
    return tuple(v ^ (i in indices) for i, v in enumerate(bits))


def chart_checks(old):
    edges = mgg_edges(2)
    field, equality, pin = 4, F(1, 1024), F(1, 4096)
    small_sets = [{i for i in range(4) if (mask >> i) & 1}
                  for mask in range(1, 16) if mask.bit_count() <= 2]
    h = min(F(sum((i in s) != (j in s) for i, j in edges), len(s)) for s in small_sets)
    assert h.denominator == 1
    epsilon = max(64*field*equality**int(h), 64*pin)
    masses = {x: trace(mul(m, bridge(1))) for x, m in old.items()}
    assert all(F(masses[x], masses[flip(x, {i})]) <= 64 for x in masses for i in range(3))
    weights, counts = {}, [F(), F()]
    for word in product(BITS, repeat=5):
        window, outside = word[:4], word[4]
        cut = sum(window[i] != window[j] for i, j in edges)
        weight = masses[window[:2]+(outside,)]*field**sum(window[:2])*equality**cut*pin**(outside != 1)
        sector = int(sum(window) > 2)
        ref = masses[(sector, sector, 1)]*field**(2*sector)
        assert weight <= ref*epsilon**(sum(v != sector for v in window)+(outside != 1))
        weights[word] = weight
        counts[sector] += weight
    removals = 0
    for word, weight in weights.items():
        sector = int(sum(word[:4]) > 2)
        if word[0] == sector:
            continue
        grown = {0}
        while True:
            new = grown | {j for a, b in edges for i, j in ((a,b), (b,a))
                           if i in grown and word[j] != sector}
            if new == grown:
                break
            grown = new
        assert weight <= weights[flip(word, grown)]*epsilon**len(grown)
        removals += 1
    for b in BITS:
        ref = masses[b, b, 1]*field**(2*b)
        assert ref <= counts[b] <= ref*(1+epsilon)**5
        wrong = sum(w for raw, w in weights.items() if int(sum(raw[:4]) > 2) == b and raw[0] != b)
        # This four-site fixture admits at most four connected rooted two-sets.
        assert wrong/counts[b] <= epsilon+4*epsilon**2
    return removals


def new_controls(word, edges, repeats, coupling, field_copies):
    inside, outside = word[:4], word[4]
    controls = [v for v in inside[:2] for _ in range(field_copies)]
    controls.extend([outside]*(3*repeats))
    for i, j in edges:
        for first, last in ((i, j), (j, i)):
            controls.extend([int(not inside[first] or inside[last])]*(repeats*coupling))
    return controls


def new_segment(controls, connector):
    result = private(controls[0])
    for c in controls[1:]:
        result = mul(mul(result, connector), private(c))
    return result


def splice_checks(old):
    connector = bridge(1)
    lo, hi = W-1, W+2
    rho = F(hi, lo)
    low, high = F(lo**2, hi), F(hi**2, lo)
    # Correcting these four endpoints deletes both cross bridges and restores the old one.
    endpoints = 0
    for u, v, s, t in product(range(3), repeat=4):
        incoming, outgoing, original = connector[v][s], connector[t][u], connector[v][u]
        accept = low*original/(incoming*outgoing)
        assert rho**-3 <= accept <= 1
        assert incoming*outgoing*accept == low*original
        endpoints += 1
    isolated = F(15*A+3, 15*A+5)
    edges = mgg_edges(2)
    checks = 0
    for repeats, coupling, field_copies in ((1, 1, 1), (2, 1, 1)):
        opened = {}
        for word in product(BITS, repeat=5):
            values = new_controls(word, edges, repeats, coupling, field_copies)
            segment = new_segment(values, connector)
            opened[word] = (sum(map(sum, segment)), values)
            cell = old[word[:2]+word[4:]]
            old_mass = trace(mul(cell, connector))
            new_mass = trace(mul(mul(mul(cell, connector), segment), connector))
            assert low <= F(new_mass, old_mass*opened[word][0]) <= high
            checks += 1
        for word, (weight, rows) in opened.items():
            for b in BITS:
                other_weight, other_rows = opened[(b, b, b, b, 1)]
                changed = sum(x != y for x, y in zip(rows, other_rows))
                ideal = isolated**(sum(other_rows)-sum(rows))
                assert rho**(-2*changed) <= F(weight, other_weight)/ideal <= rho**(2*changed)
                checks += 1
    return endpoints, checks


def path_controls():
    # One designated bit is coupled to all auxiliary spins only through these two contacts.
    # Complete exterior entries are arbitrary positive weights.
    for length in range(1, 8):
        eff = {}
        for x, y in product(BITS, repeat=2):
            tot = 0
            for h in product(BITS, repeat=length):
                tot += (3 if x == h[0] else 1)*(7 if y == h[-1] else 1)*prod(
                    5 if a == b else 1 for a, b in zip(h, h[1:]))
            eff[x, y] = tot
        for x in BITS:
            assert F(1, 7) <= F(eff[x, 1], eff[x, 0]) <= 7
    # Exact endpoint decision inequalities and closed-chart overhead at originally allowed kappa.
    kappa = 21504
    lam = F(1, 2**kappa)
    assert 128*lam**3 <= 8*lam
    assert 8*lam < F(1, 1024*64)
    assert 3-kappa//16 <= -kappa//32 and 7*kappa//128-2 >= kappa//32


if __name__ == '__main__':
    path_controls()
    old, words = old_tables()
    print(f'Summed {words} complete raw words over the doubled triple into eight open ternary tables.')
    print(f'Checked both physical endpoint chart sums and {chart_checks(old)} rooted deletions.')
    endpoints, checks = splice_checks(old)
    print(f'Checked {checks} native-segment comparisons and all {endpoints} splice corrections.')
