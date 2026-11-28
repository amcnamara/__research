"""Cold initialization and two endpoint Metropolis kernels on the single physical ring."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random, SystemRandom
from unittest.mock import patch

import passive_packet_perfect_sample as physical
from exact_rare_active_completion import grouped_phase_masses, rare_rescue
from interior_selector_marginal import bridge, private
from passive_augmented_window_sample import AugmentedWindowRing
from passive_clause_packet_controls import printed_rows, truths
from passive_packet_perfect_sample import PacketRing, coin


def endpoint_pins(ring, bit):
    pins = {v: bit for v in ring.window}
    for block in ring.blocks:
        if block.kind in ('outside_zero', 'outside_one'):
            pins[block.sites[0]] = int(block.kind == 'outside_one')
    return pins


def cold_draw(ring, rng=None):
    """Use on AugmentedWindowRing.from_frontend at its original legal strengths."""
    rng = SystemRandom() if rng is None else rng
    pins = endpoint_pins(ring, 0)
    return rare_rescue(F(2, 1 << (3*ring.N)),
                       lambda source: PacketRing.sample(ring, source, raw_pins=pins),
                       lambda: grouped_phase_masses(ring, pins), rng)


def current_endpoint(ring, raw):
    for bit in (0, 1):
        if all(raw[v] == expected for v, expected in endpoint_pins(ring, bit).items()):
            return bit
    return None


def fixed_exterior_flip(ring, draw, rng=None):
    """Hold the other raw bits and selectors. Sum and refresh every private site on acceptance."""
    rng = SystemRandom() if rng is None else rng
    raw, selectors, _, _ = draw
    if current_endpoint(ring, raw) is None:
        return draw
    source = frozenset(i for i, bit in enumerate(raw+selectors) if bit)
    target = source.symmetric_difference(ring.window)
    ratio = F(ring.mass(target, summed_cuts=True), ring.mass(source, summed_cuts=True))
    if coin(min(F(1), ratio), rng):
        return ring.complete(target, rng)
    return draw


def endpoint_entries(ring, bit):
    pins = endpoint_pins(ring, bit)
    fixed = frozenset(v for v, value in pins.items() if value)
    free = [v for v in range(ring.cut_start) if v not in pins]
    for values in product((0, 1), repeat=len(free)):
        word = fixed.union(v for v, value in zip(free, values) if value)
        yield word, ring.mass(word, summed_cuts=True)


def full_endpoint_flip(ring, draw, rng=None):
    """Streaming exhaustive reference kernel. All original residual coordinates may change."""
    rng = SystemRandom() if rng is None else rng
    bit = current_endpoint(ring, draw[0])
    if bit is None:
        return draw
    source = sum(weight for _, weight in endpoint_entries(ring, bit))
    target = sum(weight for _, weight in endpoint_entries(ring, 1-bit))
    if not coin(min(F(1), F(target, source)), rng):
        return draw
    position = rng.randrange(target)
    for word, weight in endpoint_entries(ring, 1-bit):
        if position < weight:
            return ring.complete(word, rng)
        position -= weight
    raise AssertionError('endpoint mass changed during the second pass')


def original_strength_constants():
    # Bounds are monotone beyond these rational endpoints.
    kappa, alpha = 21504, F(1, 16384)
    lam = F(1, 2**32)
    bridge_and_gate = F(101, 100)*(1+F(1, 6400))*(1+lam)*(1+2*lam)
    assert bridge_and_gate**832 < 2**15
    assert 1+F(2, 13)+F(15, 832) == F(75, 64)
    assert (1+8*lam)**65536 < 2
    high_minority = F(1, 18)-alpha
    high_margin = (F(95, 16)-F(5, kappa))*high_minority-F(21, 64)-F(1, kappa)-alpha
    assert high_margin > F(1, 1024)
    for q in (F(1, 35)-alpha, F(1, 2)):
        energy = (1-F(1, kappa))*13*F(37, 40)*q*(1-q)
        assert energy-(F(1, 16)-F(1, kappa))*q-F(21, 64)-F(1, kappa)-alpha > F(1, 1024)
    assert F(49, 16)-F(7, kappa) > 3
    assert 3*alpha-F(1, kappa)-F(1, 65536) > alpha
    assert F(41, 10)**16 < 2**33
    assert F(4, 1)*F(101, 100)*(1+F(1, 6400)) < F(41, 10)


def active_entropy_controls():
    # Native homogeneous-active gate sums, including both failed implication orientations.
    lam = F(1, 32)
    fixtures = [((1, -2, 3), (3, 1, -2)), ((-1, 2, 3), (1, -3, 2))]
    checked = repaired = 0
    for rows in fixtures:
        free_copy = F()
        for mask in product((0, 1), repeat=6):
            by_center = [[mask[3*j+i] for j, row in enumerate(rows)
                          for i, literal in enumerate(row) if abs(literal) == v] for v in (1, 2, 3)]
            false = sum(not any(bit == (lit > 0) for bit, lit in zip(mask[3*j:3*j+3], row))
                        for j, row in enumerate(rows))
            for hot in product((0, 1), repeat=3):
                hot_ports = tuple(hot[abs(x)-1] for row in rows for x in row)
                hot_loss = sum(not any(truths(row, hot)) for row in rows)
                assert false >= hot_loss-sum(x != y for x, y in zip(mask, hot_ports))
                repaired += 1
            total = F()
            for centers in product((0, 1), repeat=3):
                literals = [tuple(int(v == (lit > 0)) for v, lit in zip(mask[3*j:3*j+3], row))
                            for j, row in enumerate(rows)]
                for center, ports in zip(centers, by_center):
                    for port in ports:
                        literals.extend(((1-center, port, port), (1-port, center, center)))
                actual = prod(sum(lam**printed_rows(1, gate, row).count(0) for gate in (0, 1))
                              for row in literals)
                disagreements = sum(port != center for center, ports in zip(centers, by_center)
                                    for port in ports)
                assert actual <= (1+lam)**len(literals)*(2*lam)**(false+disagreements)
                total += actual
                checked += 1
            assert total <= (1+lam)**14*(2*lam)**false*(1+2*lam)**3
            free_copy += total
        assert free_copy <= 2**3*(1+lam)**14*(1+2*lam)**6
    return checked, repaired


def microscopic_checks():
    # An outside one, two real window bits, two padding bits, and a free old raw site.
    ring = AugmentedWindowRing(4, [(1, -2, 4)], (0, 1, 2), (1, 0, 0), (1, 2), 2, 1, 2)
    rng = Random(9017)
    pins = endpoint_pins(ring, 0)
    fixed = frozenset(v for v, value in pins.items() if value)
    real_index = physical.weighted_index
    draws = 0
    for _ in range(24):
        word = fixed | {v for v in range(ring.cut_start) if v not in pins and rng.randrange(2)}
        probabilities = []

        def record(weights, source):
            index = real_index(weights, source)
            probabilities.append(F(weights[index], sum(weights)))
            return index

        with patch.object(physical, 'weighted_index', record):
            raw, selectors, aux, colors = ring.complete(word, rng)
        assert current_endpoint(ring, raw) == 0
        private_choices = iter(aux)
        tables = []
        for block in ring.blocks:
            options, _ = ring.local_tables(block.kind, block.control_values(word))
            control = options[next(private_choices)] if block.kind in ('clause', 'reward') else options[0]
            for value in control:
                tables.append(private(value, probe=block.kind == 'probe'))
                tables.extend(bridge(1) for _ in range(ring.spacer-1))
                tables.append(bridge(1, int(block.kind == 'probe')))
        assert next(private_choices, None) is None
        assert len(colors) == len(tables)
        atom = prod(tab[i][j] for tab, i, j in zip(tables, colors, colors[1:]+colors[:1]))
        # Each expanded spacer contributes a control-independent scalar 3^(spacer-1).
        count = len(tables)//(ring.spacer+1)
        assert prod(probabilities) == F(atom, ring.mass(word, True)*3**((ring.spacer-1)*count))
        draws += 1

    small = AugmentedWindowRing(3, [(-1, 2, 3)], (0, 1), (0, 1), (0,), 2, 1, 2)
    cells = [dict(endpoint_entries(small, b)) for b in (0, 1)]
    masses = [sum(cell.values()) for cell in cells]
    hot = frozenset(small.window)
    accepted = sum(min(w, cells[1][s ^ hot]) for s, w in cells[0].items())
    cold_active = sum(w for s, w in cells[0].items() if 2*sum(v >= small.n for v in s) > small.N)
    hot_passive = sum(w for s, w in cells[1].items() if 2*sum(v >= small.n for v in s) <= small.N)
    assert accepted <= cold_active+hot_passive
    comparisons = 0
    for first, w0 in cells[0].items():
        for second, w1 in cells[1].items():
            assert w0*min(1, F(masses[1], masses[0]))*F(w1, masses[1]) == \
                   w1*min(1, F(masses[0], masses[1]))*F(w0, masses[0])
            comparisons += 1
    for b in (0, 1):
        active, total, _ = grouped_phase_masses(small, endpoint_pins(small, b))
        assert total == masses[b]
        if b == 0:
            assert active == cold_active
        for update in (full_endpoint_flip, fixed_exterior_flip):
            state = small.complete(next(iter(cells[b])), rng)
            next_state = update(small, state, rng)
            assert current_endpoint(small, next_state[0]) in (0, 1)
    # Exercise the initializer's common branch against a supplied gas state at weak
    # parameters. Its activity vanishes on every pinned or padded site.
    pins = endpoint_pins(ring, 0)

    def supplied_gas(ports, activity, envelope, source):
        assert all(activity(frozenset((v,))) == 0 for v in pins)
        free = next(v for v in range(ring.n) if v not in pins)
        return (frozenset((free,)),)

    with patch.object(physical, 'perfect_gas', supplied_gas):
        cold = cold_draw(ring, Random(7))
    assert current_endpoint(ring, cold[0]) == 0 and not any(cold[1])
    assert len(cold[3]) == len(colors)
    return draws, comparisons


def trajectory_control():
    # A positive finite fixture with a rare cold endpoint, an old sector, and a free
    # exterior bit. The kernels can resample the entire exterior at every window move.
    states = list(product((0, 1), repeat=7))
    mass = {}
    for state in states:
        count, outside, old = sum(state[:5]), state[5], state[6]
        cut = count*(5-count)
        mass[state] = F(4**count*(1+old*(1+count)), 16**cut*(7 if outside else 1))
    cold = sum(w for s, w in mass.items() if not any(s[:6]))
    shell = sum(w for s, w in mass.items() if 1 <= sum(s[:5]) <= 3)
    assert shell < cold/1000
    law = {s: w/cold if not any(s[:6]) else F() for s, w in mass.items()}
    unhit = dict(law)
    steps = 0
    for held in ((0, 1), (2, 3), (1, 4), (0, 3), (2, 4)):
        groups = {}
        for s in states:
            groups.setdefault(tuple(s[v] for v in held), []).append(s)
        next_law, next_unhit = {}, {}
        for group in groups.values():
            z = sum(mass[s] for s in group)
            total = sum(law[s] for s in group)
            alive = sum(unhit[s] for s in group)
            for s in group:
                next_law[s] = total*mass[s]/z
                next_unhit[s] = alive*mass[s]/z if sum(s[:5]) < 3 else F()
        steps += 1
        law, unhit = next_law, next_unhit
        assert sum(law.values()) == 1 and all(law[s] <= mass[s]/cold for s in states)
        assert 1-sum(unhit.values()) <= steps*shell/cold
    return steps*len(states)


def shell_paths():
    # On small cardinality paths compare the first exit with the permitted jump exactly.
    checks = 0
    for size in range(2, 49):
        for lower in range(1, (size+1)//2+1):
            for cap in range(1, size-lower+1):
                shell = set(range(lower, lower+cap))
                for first in range(lower):
                    for second in range(lower, min(first+cap, size)+1):
                        assert second in shell
                        checks += 1
    return checks


if __name__ == '__main__':
    original_strength_constants()
    native, anchors = active_entropy_controls()
    print(f'Checked {native} literal active center sums and {anchors} coherent-anchor repair bounds.')
    draws, balance = microscopic_checks()
    print(f'Checked {draws} full microscopic atoms with interior spins and {balance} cross-endpoint balances.')
    print(f'Checked {shell_paths()} allowed first exits and {trajectory_control()} evolving exterior marginals.')
    print('Verified the original-strength 17/18 bound and the 34/35 bound for J at least 13.')
