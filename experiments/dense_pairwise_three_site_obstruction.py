"""Finite controls for three adjacent trailing letters and dense visible pair potentials."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from certified_cycle_private_order import spectral
from interior_selector_marginal import A, IDENTITY, W, mul, power, private, trace_chain
from joined_pairwise_source import bit, grow
from permuted_cycle_body_edges import even_block, form
from physical_cycle_histogram_scores import raw_bridge
from physical_cycle_wall_locations import packet


TRIPLES = tuple(product((0, 1), repeat=3))


def correction(x, y, z, g, eta):
    return 1 + g * (x*y + y*z + x*z*(eta*(1-y) + g*y))


def odds(table):
    return prod(table[t] for t in TRIPLES if sum(t) % 2 == 0) / prod(
        table[t] for t in TRIPLES if sum(t) % 2 == 1)


def decimal(value):
    return D(value.numerator) / D(value.denominator)


def perron_controls():
    checks, measured = 0, []
    for spacer in (1, 2, 4):
        letters = [mul(private(c), raw_bridge(spacer)) for c in (0, 1)]
        lam, _, g = spectral(spacer)
        (a, b), (c, d) = even_block(letters[1])
        left, right = (D(c), lam-a), (D(b), lam-a)
        norm = sum(l*r for l, r in zip(left, right))
        false_scalar = form(even_block(letters[0]), left, right) / norm
        eta = (a+d-lam) / lam
        assert eta-g >= D(2) / (5*W**(spacer+1))
        assert D(12)/(35*(7*A+1)*W**(spacer+1)) <= g < 1/(5*lam)
        pure = {}
        for status in TRIPLES:
            mat = IDENTITY
            for false in status:
                mat = mul(mat, letters[1-false])
            scale = false_scalar**sum(status) * lam**(3-sum(status))
            pure[status] = form(even_block(mat), left, right) / (norm*scale)
            assert abs(pure[status]-correction(*status, g, eta)) < D('1e-130')
        for denoms in ((5, 3, 2), (2, 7, 11), (9, 4, 8)):
            beta = tuple(1/D(v) for v in denoms)
            table = {}
            for raw in TRIPLES:
                rates = [p*v for p, v in zip(beta, raw)]
                direct = sum(value*prod(p if f else 1-p for p, f in zip(rates, status))
                             for status, value in pure.items())
                assert abs(direct-correction(*rates, g, eta)) < D('1e-128')
                table[raw] = direct
                checks += 1
            x, y, z = beta
            excess = g*x*y*z*(eta-g+g*(y+eta*(x+z))+eta*g*g*x*y*z)
            assert abs((odds(table)-1)*table[1, 1, 1]-excess) < D('1e-126')
            assert odds(table).ln() >= g*(eta-g)*x*y*z/8
            if denoms == (5, 3, 2):
                measured.append(odds(table).ln())
    return checks, measured


def literal_patch_controls():
    """Three actual five-row gates and pins, true runs, grouped trailing copies, shifted probe."""
    checked = 0
    for spacer, repeats in ((1, 1), (2, 2)):
        letters = [mul(private(c), raw_bridge(spacer)) for c in (0, 1)]
        run = power(letters[1], 6)
        isolated = [mul(letter, run) for letter in letters]
        probe = mul(private(1, probe=True), raw_bridge(spacer, 1))
        segment = {}
        for selector, zero, aux in TRIPLES:
            rows = packet(selector, aux, 0, 1-zero)
            singles = [selector or zero]*repeats
            for truth in rows[:4]:
                singles.extend([truth]*repeats)
            singles.extend([rows[4]]*(repeats-1))
            mat = IDENTITY
            for truth in singles:
                mat = mul(mat, isolated[truth])
            segment[selector, zero, aux] = mat
        groups = {status: mul(mul(mul(letters[1-status[0]], letters[1-status[1]]),
                                       letters[1-status[2]]), run) for status in TRIPLES}
        for selectors in TRIPLES:
            weights = {}
            for zero in TRIPLES:
                total = 0
                for gates in TRIPLES:
                    status = tuple(v*s for v, s in zip(zero, gates))
                    mats = [segment[t, v, s] for t, v, s in zip(selectors, zero, gates)]
                    total += trace_chain([groups[status], *mats, probe, run])
                weights[zero] = F(total)
            assert odds(weights) > 1
            checked += 1
    return checked


def replica_control():
    """Swap three distinct regions together, with arbitrary exterior fields and a majority."""
    q, g, eta = 5, F(1, 64), F(1, 8)
    seeds = (1, 1 << 3, 1 << 6)
    interior = sum(s | (s << 1) for s in seeds)
    outside = 511 ^ interior
    neighbors = [(1 << ((i-1) % 9)) | (1 << ((i+1) % 9)) for i in range(9)]
    correction_scale = {t: int(4096*correction(*t, g, eta)) for t in TRIPLES}
    marked = {}
    for active in TRIPLES:
        for raw in TRIPLES:
            scalar_mass, full = 1, 0
            local = []
            for tau, zero in zip(active, raw):
                values = [q**sum(packet(tau, aux, 0, 1-zero)) for aux in (0, 1)]
                scalar_mass *= sum(values)
                local.append(values)
            for aux in TRIPLES:
                status = tuple(v*s for v, s in zip(raw, aux))
                full += prod(row[s] for row, s in zip(local, aux))*correction_scale[status]
            rates = [F(row[1]*v, sum(row)) for v, row in zip(raw, local)]
            assert full == 4096*scalar_mass*correction(*rates, g, eta)
            marked[active, raw] = full
    rows = {}
    for mask in range(512):
        active = tuple(1-bit(mask, i) for i in (0, 3, 6))
        walls = sum(bit(mask, i) != bit(mask, (i+1) % 9) for i in range(9))
        field = q**(2*(9-walls)) * prod(q+1 if bit(mask, i) else 2*q
                                       for i in range(9) if bit(interior, i))
        rows[mask] = [field*marked[active, raw]*q**sum(v or not bit(mask, i)
                      for v, i in zip(raw, (1, 4, 7))) for raw in TRIPLES]
    wired = {s: row for s, row in rows.items() if not s & outside}
    reference = [sum(row[i] for row in wired.values()) for i in range(8)]
    assert odds(dict(zip(TRIPLES, map(F, reference)))) > 1
    swaps, prefix_rows, bad_mass = 0, [], []
    for future in (0, 1):
        fixed = 1 + future
        actual = {}
        for s, row in rows.items():
            if s.bit_count()+fixed < 9:
                field = (23 if bit(s, 2) != bit(s, 5) else 1)*(3+future*(2+bit(s, 8)))
                actual[s] = [field*x for x in row]
        prefix_rows.append([sum(row[i] for row in actual.values()) for i in range(8)])
        lost = 0
        for s, row in actual.items():
            for t, other in wired.items():
                clusters = [grow(seed, seed | s | t, neighbors) for seed in seeds]
                if any(c & outside for c in clusters) or fixed+(s & outside).bit_count()+6 >= 9:
                    lost += sum(row)*sum(other)
                    continue
                moved = (s ^ t) & (clusters[0] | clusters[1] | clusters[2])
                new, second = actual[s ^ moved], wired[t ^ moved]
                for i in range(8):
                    assert row[i]*other[0] == new[0]*second[i]
                    assert row[0]*other[i] == new[i]*second[0]
                swaps += 64
        bad_mass.append(lost)
    for prefix in ((0,), (1,), (0, 1)):
        obs = [sum(prefix_rows[f][i] for f in prefix) for i in range(8)]
        variation = sum(abs(v*sum(reference)-r*sum(obs)) for v, r in zip(obs, reference))
        assert variation <= 2*sum(bad_mass[f] for f in prefix)
    return swaps


def normalize(weights):
    total = sum(weights.values())
    return {word: F(mass, total) for word, mass in weights.items()}


def information_controls():
    g, eta = F(1, 16), F(3, 8)
    original, shifted = [], []
    margins = []
    for beta, fields in (((F(1, 3), F(2, 3), F(1, 2)), (2, 3, 4)),
                         ((F(1, 4), F(1, 2), F(3, 5)), (4, 3, 2))):
        table = normalize({t: prod(v**b for v, b in zip(fields, t)) *
                           correction(*(p*b for p, b in zip(beta, t)), g, eta) for t in TRIPLES})
        theta = 1/odds(table)
        # Multiplicative Boolean lattice inversion, including the explicit cubic term.
        coeff = {}
        for word in TRIPLES:
            lower = prod(v for key, v in coeff.items() if all(a <= b for a, b in zip(key, word)))
            coeff[word] = table[word]/lower
        assert coeff[1, 1, 1] == theta < 1
        for t in TRIPLES:
            assert table[t] == prod(v for key, v in coeff.items() if all(a <= b for a, b in zip(key, t)))
        delta = g*(eta-g)*prod(beta)/8
        floor = min(table.values())
        margin = floor*delta*delta/64
        h = floor*delta/32
        new = {t: p-h*(-1)**sum(t) for t, p in table.items()}
        original.append(table)
        shifted.append(new)
        margins.append(decimal(margin))
    words = tuple(product((0, 1), repeat=6))
    p = {w: original[0][w[:3]]*original[1][w[3:]] for w in words}
    u = {w: shifted[0][w[:3]]*shifted[1][w[3:]] for w in words}
    assert sum(p.values()) == sum(u.values()) == 1
    for size in (1, 2):
        for sites in combinations(range(6), size):
            for values in product((0, 1), repeat=size):
                assert sum(p[w]-u[w] for w in words if tuple(w[i] for i in sites) == values) == 0
    entropy = lambda law: -sum(decimal(v)*decimal(v).ln() for v in law.values())
    gain = entropy(u)-entropy(p)
    assert gain >= sum(margins) > 0
    rng = Random(7311)
    for _ in range(19):
        factors = {(i, j): [rng.randint(1, 13) for _ in range(4)]
                   for i, j in combinations(range(6), 2)}
        proposal = normalize({w: prod(tab[2*w[i]+w[j]] for (i, j), tab in factors.items()) for w in words})
        kl = lambda law: sum(decimal(v)*decimal(v/proposal[w]).ln() for w, v in law.items())
        assert abs(kl(p)-kl(u)-gain) < D('1e-120')
        assert decimal(sum(v*v/proposal[w] for w, v in p.items())).ln() >= kl(p) >= gain
    # A free future bit in a purely pairwise law already gives spurious local cubic odds.
    weight = lambda w, h: F(2**(h*sum(w)), 3**h)
    for h in (0, 1):
        assert odds({w: weight(w, h) for w in TRIPLES}) == 1
    assert odds({w: weight(w, 0)+weight(w, 1) for w in TRIPLES}) != 1


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 156
        checks, contrasts = perron_controls()
        print(f'Checked {checks} conditional letter averages; log odds at K=1,2,4 are',
              ', '.join(f'{d:.8E}' for d in contrasts))
        print(f'Positive exact alternating odds in {literal_patch_controls()} literal buffered patch traces.')
        print(f'Verified {replica_control():,} three-region replica swaps and three future marginals.')
        information_controls()
        print('Matched all 21 singles/pairs, 19 dense-law entropy identities and both exact cubic fits.')
