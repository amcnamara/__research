"""Reversible head moves, physical candidate charts, and shell and influence checks."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, log, log1p
from random import Random

from guarded_quartet_physical_path import PacketChart, PacketCode, PhysicalPacketPath, quartet_code
from helper_summed_affine_switch_walk import CollapsedLaw, quartet_rows
from known_parent_xor_gas import BITS, chart_selector


def restrict_heads(path, errors):
    """The second singleton of the first guarded clause is one at a false head."""
    cells = []
    for i, cell in enumerate(path.code.cells):
        error = (errors >> i) & 1
        layers = tuple(tuple(tuple(w for w in options if ((w >> 1) & 1) == error)
                             for options in layer) for layer in cell.patterns)
        cells.append(replace(cell, patterns=layers))
    code = PacketCode(path.code.width, path.code.fixed, cells)
    return PhysicalPacketPath(path.local, code)


def physical_pair_charts(path, shared, cold_errors, hot_errors):
    """Build four phase charts with the exact reverse/forward selection multiplicities."""
    n = len(path.code.cells)
    if not 0 <= cold_errors < 1 << n or not 0 <= hot_errors < 1 << n:
        raise ValueError("head word outside its registered range")
    if hot_errors & ~cold_errors or set(shared) != set(path.code.roots):
        raise ValueError("supply every shared bit and nested error sets")
    d, j = cold_errors.bit_count(), hot_errors.bit_count()
    h = d - j
    charts = []
    for switch, errors, factor in ((0, cold_errors, comb(n-j, h)), (1, hot_errors, comb(d, h))):
        restricted = restrict_heads(path, errors)
        for phase in BITS:
            charts.append((PacketChart(restricted, phase, switch, shared, {}), factor))
    return charts


def physical_step(path, shared, errors, switch, radius, rng):
    """Draw one exact physical Barker transition of the decoded old word and switch."""
    n = len(path.code.cells)
    if switch not in BITS or not 0 <= radius <= n or not 0 <= errors < 1 << n:
        raise ValueError("invalid switch, radius or head errors")
    eligible = [i for i in range(n) if ((errors >> i) & 1) != switch]
    if len(eligible) < radius:
        return errors, switch
    changed = sum(1 << i for i in rng.sample(eligible, radius))
    cold, hot = (errors ^ changed, errors) if switch else (errors, errors ^ changed)
    charts = physical_pair_charts(path, shared, cold, hot)
    gases = [chart.gas() for chart, _ in charts]
    choose = chart_selector(gases, [chart.reference * factor for chart, factor in charts])
    while True:
        k = choose(rng)
        chart = charts[k][0]
        parts = gases[k].sample(gases[k].host, rng)
        tau, _ = path.stage.base.objects(chart.phase, frozenset().union(*parts))
        if chart.phase == int(2*sum(tau) > path.stage.base.n):
            return (hot, 1) if chart.switch else (cold, 0)


def exact_reference_checks():
    n = 8
    compared = 0
    for epsilon in (F(1, 8), F(1, 2**356)):
        theta = epsilon * ((1+epsilon)/2)**2
        law = CollapsedLaw(quartet_rows(n), epsilon)
        # Shared bits are fixed to a nonconstant word while each guarded weight is evaluated.
        words = [(((1 << n)-1) ^ mask) | (0b10110001 << n) for mask in range(1 << n)]
        cold = [law.weight(w, 0) for w in words]
        hot = [law.weight(w, 1) for w in words]
        for source in range(1 << n):
            errors = [i for i in range(n) if source & (1 << i)]
            d = len(errors)
            for h in range(d+1):
                j = d-h
                ratio = epsilon**(-n//8) * theta**j * F(comb(n, j), comb(n, d))
                for edits in combinations(errors, h):
                    dest = source ^ sum(1 << i for i in edits)
                    forward = ratio / ((1+ratio)*comb(d, h))
                    backward = 1 / ((1+ratio)*comb(n-j, h))
                    assert cold[source]*forward == hot[dest]*backward
                    compared += 1
    return compared


def packet_influence_checks():
    # Prices the same helper on a head flip and the transported helper on a root flip.
    tables = quartet_code(range(455)).cells[0].patterns[0]
    comparisons = 0
    for head, boundary, helpers in product(BITS, range(4), range(16)):
        old = tables[boundary][head | (helpers << 1)]
        head_flip = tables[boundary][(1-head) | (helpers << 1)]
        assert (old ^ head_flip).bit_count() == 16 and old.bit_count() == head_flip.bit_count()
        comparisons += 1
        for root in BITS:
            sign_flip = 1 << (1-root)
            moved = sum(((helpers >> (j ^ sign_flip)) & 1) << j for j in range(4))
            other = tables[boundary ^ (1 << root)][head | (moved << 1)]
            assert old.bit_count() == other.bit_count()
            comparisons += 1
    return comparisons


def constants():
    w = F(120, 2**96) + F(1008, 102400) / F(225, 8)
    dh, dz = 32*w, 224*w
    lh, lz = F(114, 10000), F(82, 1000)
    for delta, bound in ((dh, lh), (dz, lz)):
        assert delta+delta**2/(2*(1-delta)) < bound
    p = F(497, 1000)
    assert (1-dh)/(2-dh) > p
    assert 2*(p-F(475, 1000))**2 - (lh**2+lz**2)/8 > F(1, 20000)
    assert 400**400*4**32 > 49**49*351**351*2**142*11**32
    theta_log = -358*log(2) + 2*log1p(2**-356)
    lo, hi = 0.1, 0.125
    for _ in range(55):
        z = (lo+hi)/2
        exponent = -z*log(z)-(1-z)*log(1-z)-log(2)+356*log(2)/8+z*theta_log
        if exponent > 0:
            lo = z
        else:
            hi = z
    return 0.5-(lo+hi)/2


def physical_miniature():
    from guarded_quartet_physical_path import Cell
    from check_affine_physical_xor_path import literal_syndrome_masses, scattered
    from xor_output_parity_path import ParityPath, ParityStage

    body, flat, groups = scattered()
    microscopic = literal_syndrome_masses(body, flat, groups)
    # Edge 0 carries the switch, edge 2 the head error, edge 1 an unrestricted helper.
    layer = ((0, 1, 2, 3),)
    cell = Cell((), (1, 2), (layer, layer))
    code = PacketCode(3, ({0: 0}, {0: 1}), [cell])
    path = PhysicalPacketPath(ParityPath(body, ParityStage(body.stage, {}, 2)), code)
    comparisons = 0
    for cold, hot in ((0, 0), (1, 0), (1, 1)):
        charts = physical_pair_charts(path, {}, cold, hot)
        intervals = []
        costs = []
        for y, errors in ((0, cold), (1, hot)):
            restricted = charts[2*y][0].path
            interval = restricted.count_interval(F(1, 20), switch=y)
            denominator = sum(microscopic[y + 2*helper + 4*errors] for helper in BITS)
            assert interval[0] <= denominator <= interval[1] <= F(21, 20)*interval[0]
            factor = charts[2*y][1]
            intervals.append(tuple(factor*z for z in interval))
            costs.append(factor*denominator)
            comparisons += 1
        low = F(intervals[1][0], intervals[1][0]+intervals[0][1])
        high = F(intervals[1][1], intervals[1][1]+intervals[0][0])
        assert low <= F(costs[1], sum(costs)) <= high
        comparisons += 1
    rng = Random(18823)
    for errors, switch in ((1, 0), (0, 1)):
        result = physical_step(path, {}, errors, switch, 1, rng)
        assert result in ((1, 0), (0, 1))
    return comparisons


if __name__ == "__main__":
    print(f"{exact_reference_checks():,} reversible pair flows at literal guarded weights", flush=True)
    print(f"{packet_influence_checks()} transported local helper comparisons", flush=True)
    print(f"homogeneous critical radius {constants():.9f}; physical inequalities certified", flush=True)
    print(f"{physical_miniature()} physical mass and Barker probability enclosures, two exact transitions")
