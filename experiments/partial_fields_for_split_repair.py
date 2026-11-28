"""Check signed clone fields, exact positive row multipliers, and native coverage budgets."""

from fractions import Fraction as F
from itertools import product
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from walking_after_mandatory_occurrence_splitting import SplitRows, balanced_source


def scores(rows, field):
    return [sum(field[abs(v)-1]*(1 if v > 0 else -1) for v in row) for row in rows]


def annihilates(rows, weights, sites):
    total = [0]*sites
    for row, w in zip(rows, weights, strict=True):
        for v in row:
            total[abs(v)-1] += w*(1 if v > 0 else -1)
    return not any(total)


def split_dual(model, row_weights):
    current = {}
    for row, weight in zip(model.effective[:model.work_count], row_weights, strict=True):
        for v in row:
            current[abs(v)] = weight*(1 if v > 0 else -1)
    paid = {}
    for ports in model.fibers.values():
        offset = 0
        prefix = []
        for v in ports:
            offset += current[v]
            prefix.append(offset)
        assert offset == 0
        shift = 2-min(prefix)
        for v, value in zip(ports, prefix):
            paid[v] = F(shift+value, 2)
    weights = []
    for packet in model.packet:
        if packet < model.work_count:
            weights.append(row_weights[packet])
        else:
            weights.append(paid[abs(model.effective[packet][0])])
    assert min(weights) >= 1 and max(weights) <= 13
    assert annihilates(model.printed, weights, model.sites)
    return weights


def paired_tests(k, rng):
    arcs = oriented_graph(k, rng)
    base = frontend(k, arcs)
    model = SplitRows(base)
    old = [6]*(8*k)+[1 if u < k else 2 for u, _ in arcs for _ in range(2)]
    assert annihilates(base, old, 7*k)
    dual = split_dual(model, old)
    for _ in range(40):
        y = [rng.randint(-6, 6) for _ in range(model.sites)]
        s = scores(model.printed, y)
        assert sum(w*z for w, z in zip(dual, s)) == 0
        mass = sum(map(abs, y))
        energy = sum(map(abs, s))
        deficit = sum(max(-z, 0) for z in s)
        assert 2*mass <= 27*energy and mass <= 351*deficit
    return len(model.printed), min(dual), max(dual)


def partial_control(k, interval):
    base = balanced_source(k)
    groups = k//interval
    for j in range(groups):
        x = 2*k+3*j+1
        for bad in product(range(2), repeat=3):
            if any(bad):
                base.append(tuple(-(x+i) if b else x+i for i, b in enumerate(bad)))
        base.append((k+j*interval+1, x, x+1))
    model = SplitRows(base)
    y = [0]*model.sites
    for v, ports in model.fibers.items():
        for p in ports:
            y[p-1] = int(v <= k)+2*int(k < v <= 2*k)
    assert all(v >= 0 for v in scores(model.printed, y))
    assert len(model.printed) == 7*(4*k+8*groups)
    unsupported_work = sum(not any(y[abs(v)-1] for v in r)
                           for r in model.effective[:model.work_count])
    unsupported_descents = sum(len(ports)//2 for ports in model.fibers.values() if not y[ports[0]-1])
    assert unsupported_work+unsupported_descents == 18*groups
    norms = [sum(y[abs(v)-1]**2 for v in r) for r in model.printed]
    assert min(z for z in norms if z) == 2
    assert sum(y) == 16*k+2*groups
    return len(model.printed), unsupported_work+unsupported_descents


def main():
    rng = Random(587055)
    for k in (4, 16, 43):
        rows, least, largest = paired_tests(k, rng)
        print(f"{rows} printed rows, cancelling multiplier range {least} to {largest}")
    for k, interval in ((64, 16), (128, 64), (257, 64)):
        rows, budget = partial_control(k, interval)
        print(f"{rows} printed rows, at most {budget} simultaneous uncovered failures")


if __name__ == "__main__":
    main()
