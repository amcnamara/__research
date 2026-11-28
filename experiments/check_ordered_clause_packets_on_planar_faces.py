"""Literal order-sensitive grids, native matchgate cells and their cold error budgets."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_counted_boundaries_on_a_private_clause_cycle import common_rank, forbidden
from check_planar_cold_clause_partition import grid, pair_rows
from check_short_trace_contexts import literal_packet
from counted_boundaries_on_a_private_clause_cycle import BITS, CyclePacket, IDENTITY, matrix_product
from ordered_clause_packets_on_planar_faces import FaceGroup, OrderedFaceLaw
from planar_face_spin_weights import absolute_pfaffian, binary_log_floor, fourier, pfaffian_defect, repair_face, spin_values
from semilinear_shift_grouping import xor_clauses
from toroidal_cold_clause_partition import integer_pfaffian


def core_faces(side):
    faces = [f for j, f in enumerate(grid(side)[1]) if (sum(divmod(j, side)) % 2) == 0]
    arcs = [e for f in faces for e in zip(f, (*f[1:], f[0]))]
    fresh = (side+1)**2+1
    switch = lambda u: sum(divmod(u-1, side+1)) % 2
    core = tuple(row for j, (u, v) in enumerate(arcs)
                 for row in pair_rows(u, v, (1 ^ switch(u), switch(v)), fresh+j))
    return core, faces


def print_groups(core, specs):
    total = sum(len(kinds)+1 for _, kinds, _, _ in specs)
    first = 1 + max(abs(v) for row in core for v in row)
    stage = 0
    groups = []
    for j, (path, kinds, start, _) in enumerate(specs):
        links = []
        for i, kind in enumerate(("reset", *kinds)):
            left, right = first+stage, first+(stage+1) % total
            helper = first+total+stage
            stage += 1
            if kind == "reset":
                wanted = specs[j-1][3], start
                rows = tuple(forbidden((left, right, helper), (a, b, c)) for a, b, c in product(BITS, repeat=3)
                             for _ in range(2*((a != wanted[0])+(b != wanted[1]))))
                reset = CyclePacket((), left, right, (helper,), rows)
                continue
            edge = path[i-1:i+1]
            if kind in ("A5", "B5"):
                packet = literal_packet(left, right, helper, kind[0], edge)
            elif kind == "xor":
                rows = list(xor_clauses((*edge, helper), 0)) + list(xor_clauses((left, right, helper), 0))
                rows.extend(forbidden((left, right, helper), (1, b, c)) for b, c in product(BITS, repeat=2))
                packet = CyclePacket(edge, left, right, (helper,), tuple(rows))
            else:
                a = int(kind == "B13")
                rows = [forbidden((*edge, h), (x, y, 1-wanted)) for h, wanted in ((left, a), (right, 1-a))
                        for x, y in product(BITS, repeat=2) for _ in range(1+(x ^ y))]
                rows.append((left, right, helper))
                packet = CyclePacket(edge, left, right, (helper,), tuple(rows))
            links.append(packet)
        groups.append(FaceGroup(path, tuple(links), reset))
    return tuple(groups)


def black_grid(side, reverse=False, mixed=False):
    core, faces = core_faces(side)
    specs = []
    for j, (a, b, c, d) in enumerate(faces):
        if mixed and j % 16 == 15:
            specs.append(((a, b, c, d), ("A5",)*3, 1, 1))
            continue
        for path in ((a, b, c), (c, d, a)):
            specs.append((path[::-1] if reverse else path, ("B13", "A13") if reverse else ("A13", "B13"), 0, 0))
    return core, print_groups(core, specs)


def literal_bank(law):
    live = sorted(set(law.variables).difference(law.free))
    live += [link.packet.left for link in law.sequence] + [v for link in law.sequence for v in link.packet.helpers]
    free = dict.fromkeys(law.free, 0)
    bank = []
    for bits in product(BITS, repeat=len(live)):
        word = free | dict(zip(live, bits))
        mask = sum((word[a] ^ word[b]) << j for j, (a, b) in enumerate(law.edges))
        bank.append((mask, direct_loss(law.clauses, word)))
    return bank


def bank_mass(law, bank, pins):
    selected = sum(1 << i for i in pins)
    value = sum(b << i for i, b in pins.items())
    hist = Counter(cost for mask, cost in bank if mask & selected == value)
    return (1 << len(law.free)) * sum(n * law.activity ** d for d, n in hist.items())


def full_trace_core_sum(law, pins):
    live = sorted(set(law.variables).difference(law.free))
    result = F(0)
    for bits in product(BITS, repeat=len(live)):
        word = dict.fromkeys(law.free, 0) | dict(zip(live, bits))
        if any(word[law.edges[i][0]] ^ word[law.edges[i][1]] != b for i, b in pins.items()):
            continue
        m = IDENTITY
        for link in law.sequence:
            b = sum(word[v] for v in link.packet.edge) % 2
            m = matrix_product(m, link.matrices[b])
        result += (m[0]+m[3]) * law.activity ** direct_loss(law.core_rows, word)
    return result * (1 << len(law.free))


def local_checks(rng):
    core, faces = core_faces(1)
    path = faces[0]
    counts = [0, 0]
    worst = [0, 0]
    for size in (5, 13):
        for sequence in product(("A", "B"), repeat=3):
            specs = [(path, tuple(k+str(size) for k in sequence), 0, 0)]
            law = OrderedFaceLaw(core, print_groups(core, specs), allow_repair=True)
            assert all(law.defects)
            counts[size == 13] += 1
            assert law.optimal_distortion_fourth <= 1 << 256 and law.distortion <= 1 << 65
            worst[size == 13] = max(worst[size == 13], -binary_log_floor(1/law.distortion))
    exact = draws = native = 0
    for kinds, split in ((("A13", "B13"), False), (("xor",)*3, False), (("A5", "B5", "A5"), True)):
        scope = path[:len(kinds)+1]
        groups = print_groups(core, [(scope, kinds, 0, 0)])
        for root in (F(1, 2), F(1, 1 << 32)):
            law = OrderedFaceLaw(core, groups, eighth_root=root, allow_repair=split)
            bank = literal_bank(law)
            native += len(bank)
            if kinds[0] == "xor":
                coefficients = fourier(spin_values(law.face_values[0], 4))
                assert all(coefficients[s] for s in (3, 5, 6, 9, 10, 12, 15)) and law.defects == [0]
            for pins in ({}, {0: 0}, {0: 1, 2: 0}, {j: int(j == 0) for j in range(4)}):
                target = bank_mass(law, bank, pins)
                estimate = law.partition(pins)
                assert estimate / law.distortion <= target <= estimate * law.distortion
                exact += 1
                if target and not split:
                    sample = law.draw(rng, pins=pins)
                    assert set(sample) == {abs(v) for row in law.clauses for v in row}
                    assert all(sample[law.edges[i][0]] ^ sample[law.edges[i][1]] == b for i, b in pins.items())
                    assert direct_loss(law.clauses, sample) in {d for _, d in bank}
                    draws += 1
    reset = groups[0].reset
    bad = replace(reset, rows=(*reset.rows, (reset.left, reset.right, *reset.helpers)))
    try:
        OrderedFaceLaw(core, (replace(groups[0], reset=bad),), allow_repair=True)
    except ValueError as e:
        assert "rank one" in str(e)
    else:
        raise AssertionError("invalid separator accepted")
    return counts, worst, native, exact, draws


def grid_checks():
    results = []
    for side in (1, 2, 4, 6):
        pair = [black_grid(side, reverse, mixed=side == 6) for reverse in BITS]
        assert pair[0][0] == pair[1][0]
        types = []
        for reverse, (core, groups) in enumerate(pair):
            law = OrderedFaceLaw(core, groups, allow_repair=True)
            types.append({tuple(sorted(p.packet.edge)): p.matrices for p in law.sequence if p.packet.edge})
            flat = tuple(p for g in groups for p in (g.reset, *g.links))
            odd = sum(len(g.links) == 3 for g in groups)
            ordinary = len(groups)-odd
            m = 46*ordinary+39*odd
            assert len(law.clauses) == m and sum(bool(d) for d in law.defects) == odd
            assert law.distortion <= 2 << (64*odd) and 16*3*ordinary >= m
            common = common_rank(core, flat)
            assert common >= ordinary//2
            if not odd:
                assert common == len(set(law.variables).difference(law.free)) - 1
            witness = dict.fromkeys(law.variables, 0)
            for g in groups:
                for v in g.path:
                    witness[v] = 0 if reverse else sum(divmod(v-1, side+1)) % 2
                state = (1, 1, 1, 1) if len(g.links) == 3 else ((0, 0, 0) if reverse else (0, 1, 0))
                for i, p in enumerate(g.links):
                    witness[p.left], witness[p.right] = state[i:i+2]
                for p in (g.reset, *g.links):
                    witness[p.helpers[0]] = 1
            assert direct_loss(law.clauses, witness) == (3*ordinary+2*odd if reverse else 0)
            if side <= 2:
                mass = law.partition()
                assert mass == full_trace_core_sum(law, {})
                assert law.partition({0: 0, 2: 1}) == full_trace_core_sum(law, {0: 0, 2: 1})
                assert law.cold_decision() == (not reverse)
                if reverse:
                    assert mass <= F(1, 1 << (13*m))
                else:
                    assert mass >= 1
            results.append((side, reverse, m, common, odd))
        assert types[0] == types[1]
    return results


def native_disk_chain(cells):
    core = []
    specs = []
    for j in range(cells):
        path = tuple(range(10*j+1, 10*j+5))
        for i, (a, b) in enumerate(zip(path, (*path[1:], path[0]))):
            row = (a, b, 10*j+5+i)
            core.extend((row, tuple(-v for v in row)))
        if j:
            core.extend(row for corner in ((0, 1), (1, 0))
                        for row in pair_rows(path[0]-8, path[0], corner, 10*j+9))
        specs.append((path, ("B5",)*3, 1, 1))
    return tuple(core), print_groups(core, specs)


def disk_chain_checks():
    core, groups = native_disk_chain(1)
    law = OrderedFaceLaw(core, groups, allow_repair=True)
    path = groups[0].path
    names = sorted({abs(v) for row in law.clauses for v in row}.difference(path[:1]))
    counts = [Counter() for _ in range(8)]
    for bits in product(BITS, repeat=len(names)):
        word = {path[0]: 0} | dict(zip(names, bits))
        diffs = sum((word[a] ^ word[b]) << i for i, (a, b) in enumerate(zip(path, path[1:])))
        counts[diffs][direct_loss(law.clauses, word)] += 1
    # The unmarked separator has two helper choices for every boundary.
    assert [c[0] for c in counts] == [2*n for n in (17, 20, 4, 4, 20, 4, 4, 16)]
    true = [sum(n*law.activity**k for k, n in c.items()) for c in counts]
    p = [v/sum(true) for v in true]
    defect = p[0]*p[7]+p[2]*p[5]-p[1]*p[6]-p[3]*p[4]
    assert abs(defect) > F(1, 64)
    fitted, _, _ = repair_face(true, 17)
    q = [v/sum(fitted) for v in fitted]
    moment = sum(x*x/y for x, y in zip(p, q))
    assert moment * (1-defect**2/4) >= 1
    grow = []
    for cells in (2, 5, 16):
        core, groups = native_disk_chain(cells)
        law = OrderedFaceLaw(core, groups, allow_repair=True)
        assert all(law.defects) and len(law.clauses) == 39*cells+4*(cells-1)
        sample = dict.fromkeys(law.variables, 0)
        for i in range(cells):
            sample.update(dict.fromkeys(range(10*i+5, 10*i+9), 1))
        for link in law.sequence:
            sample[link.packet.left] = sample[link.packet.helpers[0]] = 1
        assert not direct_loss(law.clauses, sample)
        grow.append((cells, len(law.clauses)))
    return sum(sum(c.values()) for c in counts), float(abs(defect)), float(moment), grow


def repair_checks(rng):
    count = 0
    for precision in (2, 6, 17):
        for _ in range(100):
            values = [F(rng.randrange(1, 512), rng.randrange(1, 30)) * F(2) ** rng.randrange(-70, 70)
                      for _ in range(8)]
            diff = values[0]*values[7]+values[2]*values[5]-values[1]*values[6]-values[3]*values[4]
            assert pfaffian_defect(fourier(spin_values(values, 4))) == diff / 8
            fit, distortion, optimal = repair_face(values, precision)
            assert not pfaffian_defect(fourier(spin_values(fit, 4)))
            assert optimal <= distortion ** 4 <= optimal * (1 + F(1, 1 << precision)) ** 12
            left, zero, one, right = [tuple(F(rng.randrange(1, 10)) for _ in range(4)) for _ in range(4)]
            collapsed = [matrix_product(matrix_product(left, m), right) for m in (zero, one)]
            face = [collapsed[(i >> 1) & 1][2*(i & 1) + (i >> 2)] for i in range(8)]
            det = lambda m: m[0]*m[3]-m[1]*m[2]
            plus = tuple(a+b for a, b in zip(zero, one))
            minus = tuple(a-b for a, b in zip(zero, one))
            assert pfaffian_defect(fourier(spin_values(face, 4))) == det(left)*det(right)*(det(plus)-det(minus))/16
            count += 1
    return count


def skew_checks(rng):
    count = 0
    for n in range(0, 14, 2):
        for _ in range(16):
            a = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    a[i][j] = rng.choice((0, 0, 0, -4, 2, 3))
                    a[j][i] = -a[i][j]
            rows = {i: {j: F(x, 7) for j, x in enumerate(row) if x} for i, row in enumerate(a)}
            assert absolute_pfaffian(rows) == F(abs(integer_pfaffian(a)), 7 ** (n//2))
            count += 1
    return count


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--large", action="store_true", help="also evaluate both 1,603-row cold Pfaffians")
    args = parser.parse_args()
    rng = Random(350481)
    print("Independent signed skew eliminations and certified optimal disk comparisons",
          skew_checks(rng), repair_checks(rng), flush=True)
    print("Failing alphabets, maximum error in bits, literal words, pinned masses and full draws",
          local_checks(rng), flush=True)
    print("Side, reversed order, native clauses, common parity rank and separated approximate faces",
          grid_checks(), flush=True)
    print("Literal chain words, normalized defect, fitted one-cell moment and connected YES sizes",
          disk_chain_checks(), flush=True)
    if args.large:
        for reverse, wanted in ((False, 178), (True, -26252)):
            law = OrderedFaceLaw(*black_grid(6, reverse, mixed=True), allow_repair=True)
            score = binary_log_floor(law.partition())
            assert score == wanted and law.distortion < 2
            print("1,603-row reversed order, floor(log2 fitted partition)", reverse, score, flush=True)
