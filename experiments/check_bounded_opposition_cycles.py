"""Test cycle decoding, actual selector envelopes and positively weighted microscopic completions."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from crossed_control_rows_on_the_xor_path import PrintedXorRing
from sampling_bounded_opposition_cycles import OppositionCycles, from_opposition_cycle_clauses, matching_cycles, rate_bounds
from xor_output_parity_path import ParityPath, ParityStage


def perfect(items):
    if not items:
        yield ()
        return
    v = items[0]
    for i, w in enumerate(items[1:], 1):
        for tail in perfect(items[1:i]+items[i+1:]):
            yield ((v, w),)+tail


def logical_checks():
    graphs = words = 0
    for n in (2, 4, 6, 8):
        matching = tuple(perfect(tuple(range(n))))
        for a, b in product(matching, repeat=2):
            pairs, origin, masks = matching_cycles(n, a, b)
            generated = {origin}
            for mask in masks:
                generated |= {w ^ mask for w in generated}
            direct = set()
            for orientation in range(1 << len(pairs)):
                physical = sum(1 << (v if orientation >> j & 1 else w) for j, (v, w) in enumerate(pairs))
                if all(((physical >> v) ^ (physical >> w)) & 1 for v, w in b):
                    direct.add(orientation)
                words += 1
            assert generated == direct and len(generated) == 1 << len(masks)
            graphs += 1
    return graphs, words


def microscopic(rng):
    body, rows = physical_fixture()
    masses = literal_masses(body, rows)
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    a, other = ((0, 1), (2, 3)), ((0, 3), (1, 2))
    counts = draws = 0
    for b, cutoff in ((a, None), (other, 2)):
        path = OppositionCycles(raw, a, b, cutoff)
        words = {path.raw_word(i) for i in range(1 << len(path.generators))}
        assert all(path.raw_word(path.coordinates(w)) == w for w in words)
        assert path.cycle_pins({0: 1, 1: 1}) is None
        for pins in ({}, {2: 0}):
            coords = path.cycle_pins(pins)
            allowed = {w for w in words if all((w >> i) & 1 == v for i, v in pins.items())}
            lo, hi = path.count_interval(F(1, 8), coords)
            total = sum(masses[w] for w in allowed)
            assert lo <= total <= hi <= F(9, 8)*lo
            counts += 1
            bits, colors = path.prepare_sampler(coords)(rng)
            ps = tuple(bits[i] for i in body.parent_ids)
            tau = tuple(bits[i] for i in body.selector_ids)
            work = tuple(tuple(bits[i] for i in ids) for ids in body.work_ids)
            w = sum((work[2*i][0]^work[2*i+1][0]) << i for i in range(4))
            assert w in allowed
            assert body.stage.atom_weight(ps, (tau, work, colors)) == literal_weight(rows, raw.stage.base, bits, colors)
            draws += 1
    return len(masses), counts, draws


def printed_marks():
    ring = PrintedXorRing(2, 1, 20)
    rows = [ring.row(i) for i in range(ring.total)]
    a = [((1, 2), (2, 3))]
    path = from_opposition_cycle_clauses(rows, 2, len(rows)-1, a, a)
    st = path.local.stage
    selector_rate = path.rates[0]
    assert selector_rate == st.base.penalty**3
    checks = 0
    for bit, phase, site in product((0, 1), (0, 1), (0, 1, 3, ring.raw, 95, ring.selectors-1)):
        fixed = path.fixed(path.raw_word(bit))
        tau, opened, blocks, parents, lefts = fixed.local(phase, frozenset({site}))
        assert not opened and not lefts
        activity = 0
        for values in product((0, 1), repeat=len(parents)):
            h = dict(zip(parents, values))
            before = fixed.local_ratio(phase, tau, blocks, h, {}, ())
            assert 0 < before <= selector_rate
            activity += fixed.reference_probability(phase, parents, values)*before
            checks += 1
        assert fixed.activity(phase, frozenset({site})) == activity
    return ring.total, checks


def strengths():
    data = []
    for a, j in ((200000, 190), (200000, 195), (2**24, 220)):
        zeta, d = rate_bounds(a, j, j)
        limit = (F(1, 8)-zeta)//(2*d)
        assert limit > 34 and zeta + 2*limit*d <= F(1, 8) < zeta+2*(limit+1)*d
        # On each short cycle its conditional log odds are below 1/8 up to the canonical correction.
        assert limit*d/(1-4*zeta) < F(1, 8)
        data.append(limit.bit_length())
    return data


if __name__ == "__main__":
    print("perfect-matching pairs and literal port orientations", logical_checks(), flush=True)
    print("certified cutoff bit lengths", strengths(), flush=True)
    print("original printed rows and stronger selector-rate checks", printed_marks(), flush=True)
    print("literal masses, relative enclosures and full microscopic samples", microscopic(Random(61974)), flush=True)
