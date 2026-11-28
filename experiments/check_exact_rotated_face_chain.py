"""Native cold sampling after re-embedding a chain of positive four-terminal factors."""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_ordered_clause_packets_on_planar_faces import pair_rows, print_groups
from ordered_clause_packets_on_planar_faces import OrderedFaceLaw
from selecting_the_planar_fano_boundary_orders import cyclic_order


def rotated_chain(cells):
    core = []
    specs = []
    for j in range(cells):
        path = tuple(range(10*j+1, 10*j+5))
        for i, (a, b) in enumerate(zip(path, path[1:])):
            helper = 10*j+5+i
            core.extend(((a, b, helper), (-a, -b, -helper)))
        if j:
            for corner in ((0, 1), (1, 0)):
                core.extend(pair_rows(path[0]-10, path[0], corner, 10*j+8))
        specs.append((path, ("B5", "A5", "B5"), 1, 1))
    groups = []
    for group in print_groups(core, specs):
        first, middle, last = group.links
        # The four ternary rows charge a zero on each private end when the
        # retained spins differ. Removing the final clause removes its helper.
        center = replace(middle, rows=middle.rows[:4], helpers=())
        groups.append(replace(group, links=(first, center, last)))
    return tuple(core), tuple(groups)


def path_spins(differences):
    spins = 0
    bit = 0
    for i in range(3):
        bit ^= (differences >> i) & 1
        spins |= bit << (i+1)
    return spins


def defect(p):
    return p[0]*p[7] + p[2]*p[5] - p[1]*p[6] - p[3]*p[4]


def conditional_bank(law, path):
    names = sorted({abs(v) for row in law.clauses for v in row} - {path[0]})
    bank = [Counter() for _ in range(8)]
    for values in product((0, 1), repeat=len(names)):
        word = {path[0]: 0} | dict(zip(names, values))
        d = sum((word[a] ^ word[b]) << i for i, (a, b) in enumerate(zip(path, path[1:])))
        bank[d][direct_loss(law.clauses, word)] += 1
    return bank


def check_cell():
    core, groups = rotated_chain(1)
    path = groups[0].path
    fixed = OrderedFaceLaw(core, groups, allow_repair=True)
    exact = OrderedFaceLaw(core, groups, optimize_embedding=True)
    assert len(exact.clauses) == 36 and fixed.defects[0] != 0 and exact.defects == [0]
    assert cyclic_order(exact.face_factors[0][0]) == (path[0], path[1], path[3], path[2])
    bank = conditional_bank(exact, path)
    zero_counts = [counts[0] for counts in bank]
    assert [F(v, sum(zero_counts)) for v in zero_counts] == [
        F(v, 43) for v in (9, 6, 2, 4, 6, 4, 4, 8)]
    t = exact.activity
    masses = [sum(n*t**j for j, n in counts.items()) for counts in bank]
    p = [v/sum(masses) for v in masses]
    assert F(1, 64) < defect(p) < F(1, 56)
    assert exact.distortion == 1 and exact.partition() == 2*sum(masses)
    # The common NAE factors have one or two satisfying helper states.
    fixed_table = fixed.face_factors[0][1]
    fitted = [fixed_table[path_spins(d)] * (1+t)**(3-d.bit_count()) * 2**d.bit_count()
              for d in range(8)]
    q = [v/sum(fitted) for v in fitted]
    assert defect(q) == 0
    fixed_moment = sum(v*v/w for v, w in zip(p, q))
    assert fixed_moment * (1-F(1, 16384)) >= 1
    assert sum(v*v/w for v, w in zip(p, p)) == 1

    # Force a nontrivial set of retained bits in the native sampler. Every
    # difference has strictly positive cold weight.
    d = 5
    pins = {exact.edges.index((a, b)): (d >> i) & 1 for i, (a, b) in enumerate(zip(path, path[1:]))}
    assert exact.bounds(pins) == (2*masses[d], 2*masses[d])
    draw = exact.draw(Random(9018), pins=pins)
    assert set(draw) == {abs(v) for row in exact.clauses for v in row}
    assert all(draw[a] ^ draw[b] == ((d >> i) & 1) for i, (a, b) in enumerate(zip(path, path[1:])))
    assert bank[d][direct_loss(exact.clauses, draw)] > 0
    # Pin every retained difference to the draw. Its two possible global
    # orientations have the same mass. Independently sum the private fiber
    # from literal clauses with this particular named core word held fixed.
    all_pins = {i: draw[a] ^ draw[b] for i, (a, b) in enumerate(exact.edges)}
    core_probability = exact.partition(all_pins) / (2 * exact.partition(pins))
    private = sorted(set(draw) - set(exact.variables))
    private_rows = exact.clauses[len(core):]
    fiber = sum(t**direct_loss(private_rows, draw | dict(zip(private, bits)))
                for bits in product((0, 1), repeat=len(private)))
    atom = core_probability * t**direct_loss(private_rows, draw) / fiber
    assert atom == t**direct_loss(exact.clauses, draw) / (2*masses[d])
    return masses, sum(sum(c.values()) for c in bank), defect(p), fixed_moment


def check_chain(masses):
    sizes = []
    pinned_checks = 0
    for cells in (2, 3, 5):
        core, groups = rotated_chain(cells)
        exact = OrderedFaceLaw(core, groups, optimize_embedding=True)
        assert len(exact.clauses) == 36*cells + 4*(cells-1)
        assert exact.distortion == 1 and exact.defects == [0]*cells
        first = dict.fromkeys(exact.variables, 0)
        for j, group in enumerate(groups):
            for v in range(10*j+5, 10*j+8):
                first[v] = 1
            for packet in (group.reset, *group.links):
                first[packet.left] = 1
                first.update(dict.fromkeys(packet.helpers, 1))
        assert direct_loss(exact.clauses, first) == 0
        if cells == 2:
            # Use all native rows at once in the Pfaffian calculation. The
            # other expression reconstructs masses from literal single-cell
            # enumeration and sums over the two orientations and bridge pads.
            prefactor = 2 * (2*(1+exact.activity))**(cells-1)
            assert exact.partition() == prefactor * sum(masses)**cells
            for ds in ((0, 0), (1, 7), (6, 3)):
                pins = {}
                for g, d in zip(groups, ds):
                    pins.update({exact.edges.index((a, b)): (d >> i) & 1
                                 for i, (a, b) in enumerate(zip(g.path, g.path[1:]))})
                assert exact.partition(pins) == prefactor * prod(masses[d] for d in ds)
                pinned_checks += 1
        sizes.append((cells, len(exact.clauses)))
    return sizes, pinned_checks


if __name__ == "__main__":
    masses, count, error, moment = check_cell()
    print("Literal fixed-spin assignments, Pfaffian identity defect and fitted one-cell moment",
          count, float(error), float(moment))
    print("Connected cell and clause counts, pinned joint mass comparisons", check_chain(masses))
