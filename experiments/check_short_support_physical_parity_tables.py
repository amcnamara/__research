"""Exhaustive controls for short feasible supports, centered physical counts and the tilted proposal."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_passive_packet_sample import components
from check_physical_gate_graph import body_fixture
from sampling_zero_valid_physical_parity_tables import ObservedParityPath, table_index
from short_support_physical_parity_tables import (
    ShortSupportParityPath, extrapolate_mass, from_short_support_clauses, minimum_feasible_word,
)
from xor_output_parity_path import ParityPath, ParityStage


def accepts(tables, word):
    return all(mask >> table_index(scope, word) & 1 for scope, mask in tables)


def center_controls(rng):
    checks = 0
    for k in range(1, 8):
        for _ in range(48):
            pins = {e: rng.randrange(2) for e in range(k) if not rng.randrange(5)}
            tables = []
            for _ in range(rng.randrange(1, 8)):
                scope = tuple(rng.sample(range(k), rng.randint(1, min(3, k))))
                tables.append((scope, rng.randrange(1 << (1 << len(scope)))))
            solutions = [w for w in range(1 << k) if accepts(tables, w)
                         and all(w >> e & 1 == b for e, b in pins.items())]
            minimum = min((w.bit_count()-sum(pins.values()) for w in solutions), default=k+1)
            for bound in (0, rng.randrange(k+1), k):
                word = minimum_feasible_word(k, tables, pins, bound)
                if minimum > bound:
                    assert word is None
                else:
                    assert word in solutions and word.bit_count()-sum(pins.values()) == minimum
                checks += 1
    return checks


def grid_with_pairs(side, marked):
    # Join K3,3 to a square grid. Each marked grid bit is the third port of a ternary table.
    cells = side**2
    edges = {(x, x+1) for x in range(cells) if x % side != side-1}
    edges.update((x, x+side) for x in range(cells-side))
    edges.update((cells+i, cells+3+j) for i, j in product(range(3), repeat=2))
    edges.add((0, cells))
    tables = [(edge, 7) for edge in sorted(edges)]
    k = cells+6
    for x in range(marked):
        tables.append(((k, k+1, x), 124))
        k += 2
    return k, tables


def structural_cases():
    cases = []
    for side, h in ((2, 1), (3, 4), (4, 6), (6, 8)):
        k, tables = grid_with_pairs(side, h)
        neighbors = [set() for _ in range(k)]
        for scope, _ in tables:
            for v in scope:
                neighbors[v].update(set(scope)-{v})
        assert max(map(len, neighbors)) <= 6
        assert minimum_feasible_word(k, tables, maximum_weight=h-1) is None
        center = minimum_feasible_word(k, tables)
        assert accepts(tables, center) and center.bit_count() == h
        assert all(not (center >> x) & 1 for x in range(side**2+6))
        cases.append((k, h))
    return cases


def polynomial_controls(rng):
    reconstructions = pin_identities = 0
    for h in range(8):
        for u in (F(1, 128), F(2, 9), F(1, 2), F(1)):
            for _ in range(3):
                raw = [F(rng.randint(1, 20)*2**rng.randrange(20), rng.randint(1, 8)) for _ in range(1 << h)]
                polynomial = lambda t: sum(mass*t**idx.bit_count() for idx, mass in enumerate(raw))
                total = sum(raw)
                assert extrapolate_mass(h, u, 1, lambda t, eps: (polynomial(t),)*2) == (total, total)

                def enclosure(t, eps):
                    value = polynomial(t)
                    return value*(1-eps/4), value*(1+eps/4)

                lo, hi = extrapolate_mass(h, u, F(1, 100), enclosure)
                assert lo <= total <= hi <= F(101, 100)*lo
                reconstructions += 2
                joint = sum((u-1)**mask.bit_count()
                            * sum(m*u**j.bit_count() for j, m in enumerate(raw) if not (j & mask))
                            for mask in range(1 << h))
                assert joint == u**h*total
                pin_identities += 1
    return reconstructions, pin_identities


def conditional_moments(rng):
    count = 0
    for h in range(1, 5):
        for u in (F(1, 16), F(2, 7), F(3, 4)):
            for _ in range(3):
                mass = [F(0)]*(h+1)
                beta = F(1, 2)
                for _ in range(3):
                    x = [rng.randrange(2) for _ in range(h)]
                    heads = [(F(rng.randint(1, 8), 9), F(rng.randint(1, 8), 9)) for _ in range(h)]
                    beta = min(beta, *(min(p, 1-p) for pair in heads for p in pair))
                    exterior = rng.randint(1, 14)
                    for z in product(range(4), repeat=h):
                        if any(vw == 0 or (vw == 3 and b) for vw, b in zip(z, x)):
                            continue
                        value = prod((p if vw & 2 else 1-p)*(q if vw & 1 else 1-q)
                                     for vw, (p, q) in zip(z, heads))
                        mass[sum(vw < 2 for vw in z)] += exterior*value
                delta = beta**2
                z = sum(mass)
                tilted = sum(m*u**j for j, m in enumerate(mass))
                c = tilted*sum(m/u**j for j, m in enumerate(mass))/z**2
                assert c >= (1+delta*(1-delta)*(1-u)**2/u)**h
                success = u**h*z/tilted
                assert u**h <= success <= (u/(u+(1-u)*delta))**h
                assert sum(m*u**j*u**(h-j) for j, m in enumerate(mass)) == u**h*z
                count += 1
    return count


def printed_cases():
    k = 6
    edges = [(e, e+1) for e in range(k) for _ in range(24)]
    rows, outputs, parents = body_fixture(k+1, edges, None, 1, 1, 12417)
    named = list(zip(parents[1:], parents))
    tables = [((named[4], named[1], named[0]), 124), ((named[2], named[5], named[3]), 124),
              ((named[3], named[0]), 7)]
    target = from_short_support_clauses(rows, 2, 17, tables)
    model = target.path
    assert target.weight == 2 and model.accepts(model.baseline) and not model.accepts(0)
    assert len(outputs) == 24*k and len(model.ports) == 10112
    # Homogeneous ratios in the parsed order must exactly match the change of reference mass.
    checks = 0
    for phase in (0, 1):
        ratios = model.odds(phase, target.cap)
        for e, r in zip(model.free, ratios):
            toggled = model.baseline ^ (1 << e)
            assert model.reference(phase)*r == model.fixed(toggled).reference(phase)*model.unary_weight(toggled, target.cap)
            checks += 1
    return len(model.ports), checks


def microscopic_cases(rng):
    body, rows, chunks = scattered()
    masses = literal_syndrome_masses(body, rows, chunks)
    local = ParityPath(body, ParityStage(body.stage, {}, 2))
    tables = [((0, 1), 14), ((2, 0), 11)]
    path = ObservedParityPath(local, tables, reference_word=7)
    u = F(1, 128)
    marks = counts = draws = atoms = 0
    for phase in (0, 1):
        gas = path.gas(phase, u)
        for word in range(8):
            flips = {path.vertex[e] for e in path.free if (word ^ path.baseline) >> e & 1}
            for support in ((), (1,), (27,), (84,), (1, 84)):
                phys = frozenset(support)
                groups = components(path.ports, flips | phys)
                actual = path.reference(phase)*prod(gas.activity(group) for group in groups)
                expected = path.fixed(word).reference(phase)*path.fixed(word).activity(phase, phys)
                assert actual == (expected*u**(7 ^ word).bit_count() if path.accepts(word) else 0)
                marks += 1
    # The warm miniature uses unit physical weights. A nonminimum valid center puts its two free
    # flip rates in range for the nonlinear OR. The all-size proof uses a minimum center.
    fixtures = [({(0, 1): 0, (1, 2): 0}, [((2,), 2)], None),
                ({(1, 2): 0}, [((0, 2), 14)], 5)]
    for pins, obs, center in fixtures:
        stage = ParityStage(body.stage, pins, 2)
        target = ShortSupportParityPath(ParityPath(body, stage), obs, center=center)
        accepted = target.path.accepts
        total = sum(m for w, m in enumerate(masses) if accepted(w))
        base = sum(m for w, m in enumerate(masses) if all((w >> i) & 1 == b for i, b in target.path.pins.items()))
        for (lo, hi), value in ((target.count_interval(F(1, 4)), total),
                                (target.observation_probability(F(1, 4)), F(total, base))):
            assert lo <= value <= hi <= F(5, 4)*lo
            counts += 1
        bits, colors = target.prepare_sampler()(rng)
        assert set(bits) == {abs(v) for row in rows for v in row}
        assert len(colors) == len(rows)*(body.stage.base.spacer+1) and set(colors) <= {0, 1, 2}
        parents = tuple(bits[i] for i in body.parent_ids)
        tau = tuple(bits[i] for i in body.selector_ids)
        source = sum((sum(bits[body.work_ids[g][0]] for g in gs) % 2) << i
                     for i, gs in enumerate(stage.edge_groups))
        assert accepted(source)
        draws += 1
        for word in range(8):
            test_bits = dict(bits)
            for e, gs in enumerate(stage.edge_groups):
                test_bits[body.work_ids[gs[0]][0]] ^= (source ^ word) >> e & 1
            work = tuple(tuple(test_bits[v] for v in group) for group in body.work_ids)
            mass = literal_weight(rows, stage.base, test_bits, colors) if accepted(word) else 0
            lo, hi = target.atom_probability(parents, (tau, work, colors), F(1, 4))
            assert lo <= F(mass, total) <= hi <= F(5, 4)*lo
            atoms += 1
    impossible = ShortSupportParityPath(local, [((1, 2), 6), ((2, 1), 9)])
    assert impossible.count_interval(F(1, 7)) == (0, 0)
    return marks, counts, draws, atoms


if __name__ == "__main__":
    rng = Random(391104)
    print("Bounded search against exhaustive minima:", center_controls(rng), flush=True)
    print("Connected nonplanar (edge count, minimum weight):", structural_cases(), flush=True)
    print("Polynomial enclosures and pinned reconstructions:", polynomial_controls(rng), flush=True)
    print("Exterior-mixture moments and acceptance bounds:", conditional_moments(rng), flush=True)
    print("Printed host sites and centered reference ratios:", printed_cases(), flush=True)
    print("Physical component products, counts, complete draws and atom scores:", microscopic_cases(Random(8293)))
