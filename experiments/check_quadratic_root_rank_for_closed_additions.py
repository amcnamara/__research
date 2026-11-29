"""Compare carry equations, Gauss sums, unranking and original fair-tree probabilities."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from unittest.mock import patch

from check_root_support_on_mixed_quaternary_additions import conserved_rows
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_subdividing_closed_quaternary_registers import split_torus
from quadratic_root_rank_for_closed_additions import QuadraticRootLaw
from recovering_quaternary_addition_from_signed_packets import signed_packet
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, port_sign
from subdividing_closed_quaternary_registers import SubdividedRegisters


def exact_cases():
    rng = Random(73777)
    controls = Counter()
    ranks = set()
    for n in (4, 6):
        edges = cycle_matching(n)
        for j in range(11):
            crossed = {e for e in range(len(edges)) if rng.randrange(4) < j % 4}
            q = QuadraticRootLaw(make_rows(edges, crossed, rng, general=True))
            law = q.law
            seeds = 4**len(law.chords)
            actual = {law.named_word(word) for d in product(range(4), repeat=len(law.chords))
                      if (word := law.tree_trial(d)) is not None}
            assert q.count() == len(actual) == law.forest_count()
            controls["tree seeds"] += seeds
            if actual:
                assert F(1, 2**(q.rank+2)) <= q.tree_floor() <= F(len(actual), seeds)
                assert q.tree_draw(rng) in actual
            enumerate_all = n == 4 or q.rank <= 2
            indices = range(len(actual)) if enumerate_all or not actual else sorted({0, len(actual)//2})
            lifted = {law.named_word(q.unrank(i)) for i in indices}
            assert lifted <= actual and len(lifted) == len(indices)
            controls["unranked words"] += len(indices)
            for word in range(1 << min(q.dimension, 7)):
                got = q.residual(word)
                atom = [(-v) % 4 for v in law.target]
                for i, vals in enumerate(law.contributions):
                    term = vals[(word >> (2*i)) & 3]
                    atom = [(v+w) % 4 for v, w in zip(atom, term)]
                assert atom == [((got[0] >> v) & 1)+2*((got[1] >> v) & 1)
                                for v in range(len(atom))]
                controls["literal residue vectors"] += 1
            ranks.add(q.rank)
    for shift in (0, 1, 2, 3):
        rows = conserved_rows(cycle_matching(4), shift)
        q = QuadraticRootLaw(rows)
        assert (q.count() > 0) == (shift == 0)
        with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                   side_effect=lambda n, r, k, d, **kw: (r, d)):
            if q.count():
                printed, draw = q.physical_sampler(1)
                assert list(printed) == list(rows) and not loss(literal_masks(rows), draw(rng))
            else:
                try:
                    q.physical_sampler(1)
                except ValueError:
                    pass
                else:
                    raise AssertionError("an infeasible fiber reached the physical compiler")
        controls["balanced callback controls"] += 1
    return dict(controls), sorted(ranks)


def two_crossed_chords(edges):
    registers = tuple((2*i+1, 2*i+2) for i in range(len(edges)))
    rows = []
    last = 2*len(edges)
    choices = {0, 1}
    for v in sorted({u for e in edges for u in e}):
        ports = [j for j, ends in enumerate(edges) if v in ends]
        frames = []
        for j, e in enumerate(ports):
            incoming = v == edges[e][1]
            frame = (0, 2, 1, 3) if incoming and e in choices else range(4)
            sign = -1 if incoming else 1
            shift = 2 if v == 0 and j == 0 else 0
            frames.append(tuple(port_sign(j)*(sign*x+shift) % 4 for x in frame))
        (_, part), last = signed_packet(registers, ports, frames, last)
        rows.extend(part)
    return rows


def print_controls():
    rng = Random(12282)
    results = []
    graphs = [cycle_matching(n) for n in (4, 8, 16)]+[split_torus(3)]
    for edges in graphs:
        rows = two_crossed_chords(edges)
        old = ClosedQuaternaryLaw(rows)
        assert len(old.roots) == 1
        for depth in (0, 1):
            compiled = SubdividedRegisters(old, depth) if depth else None
            printed = list(compiled.rows) if compiled else list(rows)
            rng.shuffle(printed)
            q = QuadraticRootLaw(printed)
            expected = (4**len(old.chords)//8) * (compiled.fiber_size if compiled else 1)
            assert q.rank == 1 and q.count() == expected
            assert q.tree_floor() == F(expected, 4**len(q.law.chords)) == F(1,8)
            for i in (0, expected//2, expected-1):
                assert not loss(literal_masks(printed), q.law.named_word(q.unrank(i)))
            assert not loss(literal_masks(printed), q.tree_draw(rng))
            results.append((q.law.n, q.groups, q.rank, len(printed), q.tree_floor()))
    return results


if __name__ == "__main__":
    print("exact original seeds, quadratic evaluations and full unrankings", exact_cases(), flush=True)
    print("sharp rank-one original and subdivided prints", print_controls(), flush=True)
