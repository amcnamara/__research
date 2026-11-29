"""Test the chart search, physical operand names, and their ordered formulas."""

from collections import Counter
from itertools import permutations
from random import Random

from check_recover_old_clauses_from_robust_reprints import print_rows
from corner_classes_on_anonymous_reference_hubs import CornerRelation
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from ordered_old_formula_from_reference_charts import (
    OrderedOldFormula, ReferenceFrame, numbered_reference, reference_charts,
)
from recover_old_clauses_from_robust_reprints import decode_scopes
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift


def reference_keys():
    counts = Counter()
    for q in (*range(2, 31), 36, 49, 64, 72):
        standard = numbered_reference(q)
        labels = list(standard)
        Random(1289+q).shuffle(labels)
        target = {labels[v]: {labels[w] for w in nbrs} for v, nbrs in standard.items()}
        maps = list(reference_charts(target))
        keys = {tuple(chart[v] for v in standard) for chart in maps}
        assert len(keys) == len(maps)
        assert any(all(chart[i] == labels[i] for i in standard) for chart in maps)
        if q >= 5:
            assert len(maps) == 8
        if q <= 3:
            brute = 0
            edges = [(v,w) for v in standard for w in standard[v] if v<w]
            for perm in permutations(standard):
                brute += all(perm[w] in standard[perm[v]] for v,w in edges)
            assert brute == len(maps)
        if q >= 17:
            frame = ReferenceFrame(q, standard)
            assert not frame.direct
            images = {v: labels[v] for v in frame.parameters}
            checked = frame.complete(target, CornerRelation(target), images)
            assert all(checked[i] == labels[i] for i in standard)
            local = {0}
            for _ in range(3):
                local |= {w for v in local for w in standard[v]}
            assert set(frame.seed) | {v for ax in frame.axes for edge in ax for v in edge} <= local
        counts["numbered-to-received isomorphisms"] += len(maps)
        counts["hub images"] += len(maps)*len(target)
    broken = numbered_reference(9)
    u = next(iter(broken[0]))
    broken[u].remove(0)
    broken[0].remove(u)
    assert not list(reference_charts(broken))
    return dict(counts)


def old_loss(clauses, values):
    return sum(not any(values[abs(x)] ^ (x<0) for x in row) for row in clauses)


def received_wires():
    counts = Counter()
    examples = [
        ((-1,-2,-3),),
        ((1,2,3), (1,2,3), (-1,-2,-3)),
        ((-1,-2,3), (1,2,-4), (-1,-2,3)),
        ((-1,2,-3), (2,-3,4), (3,4,-1), (4,1,2)),
    ]
    for old in examples:
        lift = RobustMatchingLift(old, 13)
        numbered_rows = [row for row, _ in raw_parity_rows(lift)]
        codes = []
        names = sorted({abs(x) for row in old for x in row})
        for seed in (8,29):
            labels = list(range(1, 2*lift.fibers+1))
            Random(seed).shuffle(labels)
            scopes = {tuple(sorted(labels[v-1] for v in row)) for row in numbered_rows}
            _, geo = decode_scopes(scopes, 76*len(scopes), 19, retain_geometry=True)
            decoded = OrderedOldFormula(geo)
            origin = {geo.wire_at[labels[2*lift.modules[lift.hubs[w][0]][0][0]]]: w for w in names}
            frame_codes = []
            for code, wires in decoded.presentations():
                assert len(wires) == len(names) and len(set(wires)) == len(names)
                recovered = [tuple(sorted((1 if x>0 else -1)*origin[wires[abs(x)-1]] for x in clause))
                             for clause in code]
                assert Counter(recovered) == Counter(tuple(sorted(c)) for c in old)
                for i in range(1 << len(wires)):
                    values = {j+1: (i >> j)&1 for j in range(len(wires))}
                    named = {origin[wire]: values[j+1] for j,wire in enumerate(wires)}
                    assert old_loss(code, values) == old_loss(old, named)
                    counts["actual old word lifts"] += 1
                frame_codes.append(code)
            codes.append(sorted(frame_codes))
            counts["scrambled parity rows"] += len(scopes)
        assert codes[0] == codes[1] and codes[0]
    return dict(counts)


def complete_prints():
    source = ((-1,-2,-3),)
    lift = RobustMatchingLift(source, 13)
    tested = []
    for decorated,seed in ((False,863), (True,196)):
        old = OrderedOldFormula.from_print(
            print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, seed))
        assert old.least_code() == ((-1,-2,-3),)
        assert len(old.operand_hubs) == 3 and all(len(x) == 1 for x in old.operand_hubs.values())
        tested.append(16*len(lift.base)*(25 if decorated else 19))
    return tested


if __name__ == "__main__":
    print("All reference coordinate choices", reference_keys(), flush=True)
    print("Received operand-wire addresses and signed codes", received_wires(), flush=True)
    print("Canonical signed row from both complete scrambled printers", complete_prints(), flush=True)
