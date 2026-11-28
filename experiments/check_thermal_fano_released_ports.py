"""Exact native controls for releasing one middle-core port per Fano block."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from gram_on_a_linear_nae_core import copy
from shared_fano_nae_exteriors import fails, recognize, wire_packets
from thermal_fano_released_ports import BITS, PortStar, ReleasedPortLaw, ternary_products


def image(k, dispersed, signs=None):
    if k < 4 or k%2:
        raise ValueError('use an even cycle of length at least four')
    # One cycle plus antipodal edges, using one shared site per adjacent pair of cells.
    links = [((i, 4), ((i+1)%k, 5 if dispersed else 4)) for i in range(k)]
    links.extend(((i, 6 if dispersed else 4), (i+k//2, 6 if dispersed else 4)) for i in range(k//2))
    if signs is None:
        signs = [1]*len(links)
    rows = wire_packets(k, [(left, right, s) for (left, right), s in zip(links, signs)])
    return rows, {137*i+copy(1, 0) for i in range(k)}


def native_star(rows, released):
    packets, body_rows = recognize(rows)
    degree = Counter(v for p in packets for v in p.outside)
    body_sites = {abs(v) for row in rows for v in row}-degree.keys()
    groups, touches = {}, {}
    for v in released:
        groups[v] = [p for p in packets if v in p.ports]
        touches[v] = [row for row in body_rows if v in tuple(map(abs, row))]
        assert len(groups[v]) == 3 and len(touches[v]) == 8
        assert len([row for row in rows if v in tuple(map(abs, row))]) == 14
    return groups, touches, degree, body_sites


def pinned_obstruction():
    rows, released = image(4, True)
    groups, body_rows, degree, body_sites = native_star(rows, released)
    fixed = {v: 0 for v in body_sites-released}
    for i in range(4):
        for e in (0, 1):
            fixed[137*i+copy(3+e, 0)] = 1
    pins = {}
    local_rows = {}
    for v in released:
        current = list(body_rows[v])
        assert all(not fails(row, fixed | {v: b}) for b in BITS for row in current)
        for j, packet in enumerate(groups[v]):
            x, = (u for u in packet.outside if degree[u] == 2)
            packet_rows = [row for row in rows if len(set(packet.outside).intersection(map(abs, row))) == 2]
            current.extend(packet_rows)
            pair = [row for row in packet_rows if v in row]
            at_x, = (row for row in pair if x in row)
            other, = (row for row in pair if x not in row)
            companion, = set(at_x)-{v, x}
            y, z = sorted(set(other)-{v})
            pins.update({companion: int(j != 0), y: 0, z: 1})
        assert len(current) == 26
        local_rows[v] = current
    checks = 0
    for t in (F(1, 32), F(1, 8), F(1, 6), F(6, 35), F(7, 40), F(1, 5), F(1, 2)):
        for v in released:
            star = PortStar(v, groups[v], body_rows[v], fixed, pins, degree, t)
            direct = {}
            for x in product(BITS, repeat=3):
                word = fixed | pins | dict(zip(star.scope, x))
                terms = []
                for b in BITS:
                    terms.append(t**sum(fails(row, word | {v: b}) for row in local_rows[v]))
                assert terms[1]/terms[0] == t**(sum(x)-1)
                assert sum(terms) == star.table[x]
                direct[x] = sum(terms)
                checks += 1
            products = ternary_products(direct)
            assert products[1] == products[2] == products[3]
            assert products[0]/products[1] == (t+1/t)/2
            assert star.certified() == (t*t-6*t+1 <= 0)
        if t*t-6*t+1 > 0:
            try:
                ReleasedPortLaw(rows, fixed, pins, t)
            except ValueError as exc:
                assert 'certified winding' in str(exc)
            else:
                raise AssertionError('nonwindable star entered winding sampler')
        else:
            assert len(ReleasedPortLaw(rows, fixed, pins, t).stars) == 4
    return checks


def local_odds_controls():
    ratios = 0
    for t in (F(1, 4096), F(1, 8), F(2, 3), F(63, 64)):
        a0 = 4+3*t+t**3
        a1 = 1+3*t+3*t**3+t**6
        assert 6*(3+t)*a1-a0**2 == sum(c*t**i for i, c in enumerate((2, 36, 9, 46, 12, 0, 17, 6)))
        assert 3*a0**2-4*(3+t)**2 == sum(c*t**i for i, c in enumerate((12, 48, 23, 24, 18, 0, 3)))
        expected = (2*(3+t)*a1/a0**2, (a0/(2*(3+t)))**2)
        for q, r in product(BITS, repeat=2):
            for fixed in product((None, 0, 1), repeat=3):
                table = {}
                for p, x in product(BITS, repeat=2):
                    weight = 0
                    for y, z, w in product(BITS, repeat=3):
                        if any(a is not None and a != b for a, b in zip(fixed, (y, z, w))):
                            continue
                        # The three port values label the three disjoint perfect matchings.
                        rows = ((p, x, y), (p, z, w), (q, x, z), (q, y, w), (r, x, w), (r, y, z))
                        weight += t**sum(len(set(row)) == 1 for row in rows)
                    table[p, x] = weight
                cross = table[0, 0]*table[1, 1]/(table[0, 1]*table[1, 0])
                assert t <= cross <= 1
                if fixed == (None, None, None):
                    assert cross == expected[int(q != r)] and cross >= F(1, 3)
                if None not in fixed:
                    assert cross == t
                ratios += 1
    return ratios


def mixture_controls():
    checked = 0
    for s in (F(2, 5), F(3, 7), F(7, 16), F(1, 2), F(4, 5)):
        t = s*s
        for odds in product((t, (1+t)/2, F(1)), repeat=3):
            for odds_port in (t**-1, t**-2, s**-3, F(1, 3)):
                table = {x: 1+odds_port*prod(r**v for r, v in zip(odds, x)) for x in product(BITS, repeat=3)}
                h = ternary_products(table)
                assert h[0] == max(h)
                holds = h[0] <= sum(h[1:])
                u = s+1/s
                if u*u-2*u <= 2 or sum(odds) >= 1:
                    assert holds
                if odds == (t, t, t) and odds_port == s**-3:
                    assert holds == (u*u-2*u <= 2)
                checked += 1
    return checked


def native_probability(law, word, z):
    mask = law.boundary.coherent_mask(sum(word[v] << j for j, v in enumerate(law.boundary.sites)))
    probability = law.boundary.weight(mask)/z
    fillings = [(f, tuple(word[v] for v in f.contacts)) for f in law.ordinary]
    for star in law.stars:
        keys = star.keys(word)
        b = word[star.port]
        port_weights = star.port_weights(keys)
        probability *= port_weights[b]/sum(port_weights)
        fillings.extend(zip(star.fillings[b], keys))
    for filling, key in fillings:
        bits = tuple(word[v] for v in filling.packet.outside)
        probability *= dict(filling.options[key])[bits]/filling.sums[key]
    return probability


def joint_controls():
    rng = Random(499150)
    atoms = repairs = lifted = 0
    for dispersed in (False, True):
        for k in (4, 6):
            signs = [rng.choice((-1, 1)) for _ in range(3*k//2)]
            rows, released = image(k, dispersed, signs)
            _, _, degree, body = native_star(rows, released)
            assert len(rows) == 228*k and len(body) == 41*k+1
            shared = {v for v, d in degree.items() if d == 2}
            assert len(shared) == 3*k//2
            # Keep every exterior free on k=4. Pin three shared sites on k=6.
            pins = {v: rng.randrange(2) for v in sorted(shared)[:3]} if k == 6 else {}
            if k == 6 and not dispersed:
                pins.update({v: rng.randrange(2) for v in sorted(degree.keys()-shared)[::5]})
            gauge = {v: rng.randrange(2) for v in body | degree.keys()}
            gauged = [tuple(-lit if gauge[abs(lit)] else lit for lit in row) for row in rows]
            rng.shuffle(gauged)
            fixed = {v: rng.randrange(2) for v in body-released}
            t = F(1, 8) if k == 4 else F(3, 5)
            law = ReleasedPortLaw(gauged, fixed, pins, t)
            assert all(s.max_loss == 26 for s in law.stars)
            if k == 4:
                for s in law.stars:
                    assert sorted(map(len, s.contacts)) == ([1, 1, 1] if dispersed else [0, 0, 3])
            n = len(law.boundary.sites)
            z = law.relative_partition(F(1, 8), F(1, 16), rng)
            for _ in range(5):
                word = law.sample(F(1, 8), rng)
                assert word.keys() == body | degree.keys()
                assert all(word[v] == b for v, b in (fixed | pins).items())
                assert native_probability(law, word, z) == t**sum(fails(row, word) for row in gauged)/z
                lifted += 1
            # A direct microscopic sum in one star, conditioned on a boundary word.
            s = law.stars[0]
            raw = [row for row in gauged if s.port in tuple(map(abs, row)) or
                   any(len(set(p.outside).intersection(map(abs, row))) == 2 for p in s.group)]
            assert len(raw) == 26
            private = sorted(({v for p in s.group for v in p.outside}-set(s.scope))-pins.keys())
            boundary = dict(zip(s.scope, [rng.randrange(2) for _ in s.scope]))
            direct = 0
            for bits in product(BITS, repeat=len(private)+1):
                word = fixed | pins | boundary | dict(zip([s.port, *private], bits))
                direct += t**sum(fails(row, word) for row in raw)
                atoms += 1
            assert direct == s.table[tuple(boundary[v] for v in s.scope)]
            # Enumerate all pairs of inconsistent edges with a designated broken endpoint.
            total2 = 0
            for u in range(1 << n):
                coherent = law.boundary.coherent_mask(u)
                w = law.boundary.weight(coherent)
                for i, j in combinations(range(n), 2):
                    defect = coherent ^ (1 << (2*i)) ^ (1 << (2*j))
                    q = law.boundary.weight(defect)
                    assert q*t**6 <= w
                    total2 += q
                    repairs += 1
            assert total2 <= comb(n, 2)*t**-6*z
    return lifted, atoms, repairs


if __name__ == '__main__':
    print(f'Checked {pinned_obstruction()} native three-wire weights on complete released-port stars.')
    print(f'All {local_odds_controls()} branch odds matched their pinning bounds and private-bit formulas.')
    print(f'Checked {mixture_controls()} rational three-branch mixtures at the arbitrary-field threshold.')
    samples, cells, pairs = joint_controls()
    print(f'Verified {samples} joint full words, {cells} direct star fillings and {pairs} two-defect repairs.')
