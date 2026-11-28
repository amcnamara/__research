"""Four native gate letters, their quartic odds, and matched three-site marginals."""

from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from certified_cycle_private_order import spectral
from dense_pairwise_three_site_obstruction import correction as triple, decimal, normalize
from interior_selector_marginal import IDENTITY, W, mul, power, private
from joined_pairwise_source import bit, grow
from permuted_cycle_body_edges import even_block, form
from physical_cycle_histogram_scores import raw_bridge
from physical_cycle_wall_locations import packet


WORDS = tuple(product((0, 1), repeat=4))


def correction(x, y, z, w, g, eta):
    dy, dz = eta+(g-eta)*y, eta+(g-eta)*z
    return 1+g*(x*y+y*z+z*w+x*z*dy+y*w*dz+x*w*dy*dz)+g*g*x*y*z*w


def parity_odds(table):
    return (prod(v for t, v in table.items() if sum(t) % 2 == 0) /
            prod(v for t, v in table.items() if sum(t) % 2 == 1))


def perron_checks():
    checks, measured = 0, []
    for spacer in (1, 2, 4, 8):
        lam, _, g = spectral(spacer)
        letters = [mul(private(c), raw_bridge(spacer)) for c in (0, 1)]
        (a, b), (c, d) = even_block(letters[1])
        left, right = (D(c), lam-a), (D(b), lam-a)
        norm = sum(l*r for l, r in zip(left, right))
        false_scale = form(even_block(letters[0]), left, right)/norm
        eta = (a+d-lam)/lam
        assert 0 < g < eta/5 and g < D('0.01') and 0 < eta < 1
        pure = {}
        for status in WORDS:
            matrix = IDENTITY
            for false in status:
                matrix = mul(matrix, letters[1-false])
            scalar = false_scale**sum(status)*lam**(4-sum(status))
            pure[status] = form(even_block(matrix), left, right)/(norm*scalar)
            assert abs(pure[status]-correction(*status, g, eta)) < D('1e-178')
        for denominators in ((5, 3, 2, 7), (2, 2, 2, 2), (29, 8, 13, 23)):
            beta = tuple(1/D(n) for n in denominators)
            table = {}
            for raw in WORDS:
                rates = [p*t for p, t in zip(beta, raw)]
                direct = sum(v*prod(p if f else 1-p for p, f in zip(rates, s))
                             for s, v in pure.items())
                table[raw] = correction(*rates, g, eta)
                assert abs(direct-table[raw]) < D('1e-176')
                checks += 1
            contrast = parity_odds(table).ln()
            assert contrast >= g*eta**2*prod(beta)/512
            if denominators[0] == 5:
                measured.append(contrast)
    return checks, measured


def cross_determinants():
    checks = 0
    for g, eta in ((F(1, 1000), F(1, 8)), (F(1, 320), F(1, 32))):
        rates = list(product((F(0), F(1, 39), F(1, 7), F(1, 2)), repeat=4))
        rare = F(1, 2**195)
        rates.extend(((rare,)*4, (F(1, 2), rare, rare, F(1, 2))))
        for x, y, z, w in rates:
            f = lambda a, b: correction(a, y, z, b, g, eta)
            left, right = triple(x, y, z, g, eta), triple(y, z, w, g, eta)
            det = (1-y)*(eta+g*y)*(1-z)*(eta+g*z)
            assert f(x,w)*f(0,0)-f(x,0)*f(0,w) == g*x*w*det
            assert f(x,0)*f(0,w) == left*right
            table = {s: correction(*(v*b for v, b in zip((x,y,z,w), s)), g, eta) for s in WORDS}
            odds = parity_odds(table)
            assert (odds > 1) == bool(x*y*z*w)
            assert odds >= 1+g*eta**2*x*y*z*w/512
            checks += 1
    return checks


def literal_patch_checks():
    tested = 0
    for spacer, repeats in ((1, 1), (2, 2)):
        letters = [mul(private(c), raw_bridge(spacer)) for c in (0, 1)]
        run = power(letters[1], 6)
        singles = [mul(letter, run) for letter in letters]
        probe = mul(mul(private(1, probe=True), raw_bridge(spacer, 1)), run)
        parts = {}
        for selector, zero, gate in product((0, 1), repeat=3):
            rows = packet(selector, gate, 0, 1-zero)
            controls = [selector or zero]*repeats
            for value in rows[:4]:
                controls.extend([value]*repeats)
            controls.extend([rows[4]]*(repeats-1))
            matrix = IDENTITY
            for value in controls:
                matrix = mul(matrix, singles[value])
            parts[selector, zero, gate] = matrix
        groups = {}
        for status in WORDS:
            matrix = IDENTITY
            for false in status:
                matrix = mul(matrix, letters[1-false])
            groups[status] = mul(matrix, run)
        # Join the two halves across the trace. Both caches retain the order of all
        # four marks and the demand on the original probe's connector.
        left, right = {}, {}
        for selectors in WORDS:
            weights = {}
            for raw in WORDS:
                total = 0
                for gates in WORDS:
                    keys = tuple(zip(selectors, raw, gates))
                    status = tuple(t*s for t, s in zip(raw, gates))
                    k0, k1 = (status, keys[:2]), keys[2:]
                    if k0 not in left:
                        left[k0] = mul(mul(groups[status], parts[keys[0]]), parts[keys[1]])
                    if k1 not in right:
                        right[k1] = mul(mul(parts[keys[2]], parts[keys[3]]), probe)
                    total += sum(left[k0][u][v]*right[k1][v][u]
                                 for u, v in product(range(3), repeat=2))
                weights[raw] = total
            assert prod(v for s, v in weights.items() if sum(s)%2 == 0) > \
                   prod(v for s, v in weights.items() if sum(s)%2 == 1)
            tested += 1
    return tested


def exchange_checks():
    # Four seed/guard branches touching a common exterior selector. A second
    # exterior bit changes the outer field and the slack in the global majority.
    seeds = tuple(1 << (2*j) for j in range(4))
    interiors = tuple(s | (s << 1) for s in seeds)
    outside = 1 << 8
    edges = [(2*j, 2*j+1) for j in range(4)] + [(2*j+1, 8) for j in range(4)]
    neighbors = [sum(1 << v for edge in edges if i in edge for v in edge if v != i) for i in range(9)]
    q, g, eta, scale = 5, F(1, 64), F(1, 8), 64**3
    mark = {s: int(scale*correction(*s, g, eta)) for s in WORDS}
    local = {}
    for selectors, raw in product(WORDS, repeat=2):
        rows = [[q**sum(packet(tau, gate, 0, 1-t)) for gate in (0, 1)]
                for tau, t in zip(selectors, raw)]
        total = sum(prod(r[b] for r, b in zip(rows, gates))*mark[tuple(t*b for t, b in zip(raw, gates))]
                    for gates in WORDS)
        rates = [F(r[1]*t, sum(r)) for r, t in zip(rows, raw)]
        assert total == scale*prod(map(sum, rows))*correction(*rates, g, eta)
        local[selectors, raw] = total
    rows = {}
    for mask in range(512):
        selectors = tuple(1-bit(mask, 2*j) for j in range(4))
        agreements = sum(bit(mask, i) == bit(mask, j) for i, j in edges)
        fields = prod(q+1 if bit(mask, j) else 2*q for j in range(8))
        rows[mask] = [fields*q**(2*agreements)*local[selectors, raw]*
                      q**sum(t or not bit(mask, 2*j+1) for j, t in enumerate(raw)) for raw in WORDS]
    wired = {s: row for s, row in rows.items() if not s & outside}
    reference = [sum(row[i] for row in wired.values()) for i in range(16)]
    assert parity_odds(dict(zip(WORDS, map(F, reference)))) > 1
    swaps, futures, failed = 0, [], []
    for future in (0, 1):
        fixed = 1+future
        actual = {s: [(13+7*bit(s, 8)+3*future*(1+bit(s, 8)))*v for v in row]
                  for s, row in rows.items() if s.bit_count()+fixed < 11}
        futures.append([sum(row[i] for row in actual.values()) for i in range(16)])
        loss = 0
        for first, physical in actual.items():
            for second, ref in wired.items():
                regions = [grow(seed, seed | first | second, neighbors) for seed in seeds]
                if any(c & ~v for c, v in zip(regions, interiors)) or fixed+bool(first & outside)+8 >= 11:
                    loss += sum(physical)*sum(ref)
                    continue
                moved = (first ^ second) & sum(regions)
                a, b = actual[first ^ moved], wired[second ^ moved]
                # The two rows of anchored products and their common entry imply
                # the identity for each of the 256 pairs of quartet values.
                for i in range(16):
                    assert physical[i]*ref[0] == a[0]*b[i]
                    assert physical[0]*ref[i] == a[i]*b[0]
                swaps += 256
        failed.append(loss)
    for allowed in ((0,), (1,), (0, 1)):
        obs = [sum(futures[f][i] for f in allowed) for i in range(16)]
        variation = sum(abs(v*sum(reference)-r*sum(obs)) for v, r in zip(obs, reference))
        assert variation <= 2*sum(failed[f] for f in allowed)
    return swaps


def matched_margins():
    g, eta = F(1, 512), F(1, 8)
    targets, shifts, floor_gain = [], [], D(0)
    for beta, fields in (((F(1, 3), F(1, 5), F(1, 2), F(1, 4)), (3, 1, 2, 5)),
                         ((F(1, 2), F(1, 7), F(1, 4), F(1, 2)), (2, 4, 3, 1))):
        table = normalize({s: prod(v**b for v, b in zip(fields, s))*
                           correction(*(p*b for p, b in zip(beta, s)), g, eta) for s in WORDS})
        delta, floor = g*eta**2*prod(beta)/512, min(table.values())
        h = floor*delta/32
        targets.append(table)
        shifts.append({s: v-h*(-1)**sum(s) for s, v in table.items()})
        floor_gain += decimal(floor*delta**2/64)
    words = tuple(product((0, 1), repeat=8))
    p = {w: targets[0][w[:4]]*targets[1][w[4:]] for w in words}
    u = {w: shifts[0][w[:4]]*shifts[1][w[4:]] for w in words}
    assert sum(p.values()) == sum(u.values()) == 1
    cells = 0
    for k in (1, 2, 3):
        for sites in combinations(range(8), k):
            difference = defaultdict(F)
            for w in words:
                difference[tuple(w[i] for i in sites)] += p[w]-u[w]
            assert all(v == 0 for v in difference.values())
            cells += len(difference)
    entropy = lambda law: -sum(decimal(v)*decimal(v).ln() for v in law.values())
    gain = entropy(u)-entropy(p)
    assert gain > floor_gain > 0
    rng = Random(13642)
    for _ in range(12):
        factors = {ids: {v: rng.randrange(1, 11) for v in product((0, 1), repeat=3)}
                   for ids in combinations(range(8), 3)}
        q = normalize({w: prod(table[tuple(w[i] for i in ids)] for ids, table in factors.items()) for w in words})
        kl = lambda law: sum(decimal(v)*decimal(v/q[w]).ln() for w, v in law.items())
        assert abs(kl(p)-kl(u)-gain) < D('1e-165')
        assert decimal(sum(v*v/q[w] for w, v in p.items())).ln() >= kl(p) >= gain
    return cells


if __name__ == '__main__':
    with localcontext() as context:
        context.prec = 205
        n, logs = perron_checks()
        print(f'Checked {n} independent four-letter averages and {cross_determinants()} exact cross determinants.')
        print('Quartic log odds at spacers 1, 2, 4, 8:', ', '.join(f'{v:.8E}' for v in logs))
        print(f'Positive integer parity contrasts in {literal_patch_checks()} buffered four-gate traces.')
        print(f'Checked {exchange_checks():,} simultaneous quartet exchanges and three exterior observations.')
        print(f'Matched {matched_margins()} marginal cells through order three and 12 complete cubic laws.')
