"""Physical allocations, exact comparison stars and complete scored marker circuits."""

from collections import Counter
from itertools import product
from random import Random

from check_broadcasting_marker_orientations_on_the_native_cycle import native_basis, physical_word
from check_sat_loss_at_five_row_junctions import literal_masks
from scored_marker_native_gates import ScoredTokenCompiler


def inspect_layout(comp):
    p, bus = comp.program, comp.count_bus
    data = [comp.reg[name] for name in p.names]
    assert len(data) == len(set(data))
    digits = tuple(comp.reg[name] for name in comp.digit_names)
    assert digits == tuple(bus.banks[s][0] for s in bus.digit_slots)
    assert comp.count_data == bus.banks[bus.flag_slot][0]
    reserved = {comp.shift_leaf, abs(comp.blocks[0][6+2*comp.decorated][1]),
                comp.donor, comp.receiver, *(abs(comp.blocks[i][-3][2]) for i in (1, 2)),
                comp.count_data, *digits}
    assert len(reserved) == len(digits)+7 and reserved.isdisjoint(data)
    occupied = set()
    for wire in (*data, *reserved):
        orbit = comp.orbit[wire]
        assert len(orbit) == p.k and occupied.isdisjoint(orbit)
        occupied.update(orbit)
        slot = comp.block[wire]
        for site, v in enumerate(orbit):
            block = comp.blocks[site*comp.stride+slot]
            assert any(abs(lit) == v for row in block for lit in row)
    return len(occupied)


def flag_layers(control_count):
    if control_count < 2:
        return 3*control_count
    return 18*(2*control_count-3)


def count_layouts():
    results = []
    for k, spacing in ((4, 2), (6, 2), (8, 3), (12, 12), (20, 2)):
        for decorated in (False, True):
            comp = ScoredTokenCompiler(k, spacing, decorated)
            occupied = inspect_layout(comp)
            logical = list(comp.program.gates())
            instructions = Counter(g[0] for g in logical)
            costs = dict(x=0, cx=3, ccx=18, shift=24, broadcast=27)
            expected = 3+sum(cost*instructions[op] for op, cost in costs.items())
            width = len(comp.digit_names)
            count_ops = [g for g in logical if g[0] == "count"]
            assert len(count_ops) == 3
            for _, _, relation, bound, _ in count_ops:
                expected += 6+6*width+flag_layers(width)
                if relation == "le":
                    expected += sum(flag_layers(width-j) for j in range(width) if bound >> j & 1)
            actual = Counter()
            for op, *args in comp.gates():
                actual[op] += 1
                if op == "h" and args[0] == comp.anchor:
                    actual["anchor H"] += 1
            assert actual["row"]+actual["star_angles"] == expected
            assert actual["anchor H"] == 4*instructions["broadcast"]+8*width*len(count_ops)
            assert actual["star_angles"] == 6*width*len(count_ops)
            results.append((k, occupied, expected, actual["anchor H"]))
    return results


def split_stars(gates):
    """Split on H-star-H triples. Every returned piece begins and ends in the basis."""
    normal = []
    stream = iter(gates)
    for op, *args in stream:
        if op != "star_angles":
            normal.append((op, *args))
            continue
        before = normal.pop()
        assert before[0] == "h" and next(stream) == before
        if normal:
            yield "ordinary", normal
            normal = []
        yield "star", (before[1], args[0])
    if normal:
        yield "ordinary", normal


def star_basis(comp, wire, terms, word):
    """Evaluate the true signed rows on all local Hadamard slopes with exact angles."""
    bits = [1 << (v-1) for v in comp.orbit[wire]]
    clear = word & ~sum(bits)
    rows = []
    for slot, angle in terms:
        for j in (-3, -1):
            for pos, neg in literal_masks(comp.addressed_rows(slot, j)):
                assert ((pos | neg) & sum(bits)).bit_count() <= 1
                rows.append((pos, neg, angle))

    def charge(value):
        return sum(a for pos, neg, a in rows if not (value & pos) and value & neg == neg)

    base = charge(clear)
    assert base == 0
    for bit in bits:
        slope = charge(clear | bit)-base
        assert int(slope) == slope
        if int(slope) % 2:
            word ^= bit
    return word


def replay(comp, pieces, word):
    for kind, data in pieces:
        if kind == "star":
            word = star_basis(comp, *data, word)
        else:
            word, _, _ = native_basis(comp, data, word)
    return word


def compare_spans():
    rng = Random(7013)
    comparisons = 0
    for decorated in (False, True):
        comp = ScoredTokenCompiler(4, 2, decorated)
        for source, relation, bound, dest in (
            ("leader", "eq", 1, "unique_leader"), ("mark", "le", 2, "within_cap"),
            ("local_good", "eq", 4, "all_good"),
        ):
            pieces = tuple(split_stars(comp.instruction(("count", source, relation, bound, dest))))
            assert sum(kind == "star" for kind, _ in pieces) == 6*len(comp.digit_names)
            for count in range(comp.program.k+1):
                state = {name: rng.randrange(16) for name in comp.program.names}
                for name in comp.program.scratch:
                    state[name] = 0
                state[source] = sum(1 << i for i in rng.sample(range(4), count))
                actual = replay(comp, pieces, physical_word(comp, state))
                if (count == bound if relation == "eq" else count <= bound):
                    state[dest] ^= 15
                assert actual == physical_word(comp, state)
                comparisons += 1
    return comparisons


def complete_paths(elect=False):
    checked = 0
    for decorated, accepted in product((False, True), (False, True)):
        comp = ScoredTokenCompiler(4, 2, decorated, elect=elect)
        # A conflicting ID forces the fair fallback. The accepted fixture has two walls.
        ids = (9, 4, 11, 3) if accepted else (4, 4, 11, 3)
        inputs = (10, 1, 5, 9, ids)
        if elect:
            # Site zero wins either election. The second fixture has a
            # duplicated nonminimum ID, discovered only during traversal.
            ids = (0, 4, 11, 3) if accepted else (0, 4, 11, 4)
            inputs = (11, 0, 5, 9, ids)
        state = comp.program.initial(*inputs)
        actual = replay(comp, split_stars(comp.gates()), physical_word(comp, state))
        logical = comp.program.evaluate(comp.program.gates(), state.copy())
        assert comp.program.successful(inputs[0], inputs[1], inputs[3], ids) == accepted
        assert logical["accept"] == 15*accepted
        reported = logical["report"]
        assert reported == (1 if accepted else 5)
        logical["report"] = 0
        assert actual == (physical_word(comp, logical) | reported)
        checked += 1
    return checked


if __name__ == "__main__":
    print("Sizes, allocated private sites, native layers and anchor Hadamards", count_layouts(), flush=True)
    print("Literal comparison spans preserving all other registers", compare_spans(), flush=True)
    print("Complete accepted and fallback native paths", complete_paths())
    print("Complete elected and losing-ID-collision native paths", complete_paths(elect=True))
