"""Exact source inequalities on signed SAT components and a three-source quantum network."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from check_cost_of_avoiding_local_loss_ceilings import upper_root
from check_mixed_grouped_thresholds_and_joint_corner_budgets import bicycle
from check_modes_of_whole_component_failure_priors import literal_masks


def numerical_bounds():
    eta, cutoff = F(1, 2**25), F(3, 32)
    ln2 = F(693148, 10**6)
    partial = sum(2*F(1, (2*i+1)*3**(2*i+1)) for i in range(8))
    assert partial+F(2, 17*3**17)*F(9, 8) < ln2
    tau = F(1, 4)-18*eta
    rates = {}
    for k, edits, benchmark in ((2, 0, F(25958, 10**8)), (2, F(1, 20), F(958, 10**8)),
                                (497, 0, F(22, 10**8)), (630, 0, F(4, 10**10))):
        gap = tau/2-cutoff-F(edits)/2
        rate = F(8, 15*k)*gap**2-40*eta*ln2
        assert gap > 0 and rate > benchmark
        rates[k, str(edits)] = float(rate)
    margins = {}
    for k, benchmark in ((1, F(3092, 10**5)), (8129, F(227, 10**5)),
                         (9400, F(9, 10**5)), (9450, F(77, 10**7))):
        diff = tau/2-upper_root(5*eta*k*ln2)-cutoff
        assert diff > benchmark
        margins[k] = float(diff)
    assert [1+2**(d-1)*(2**d-1) for d in (5, 7)] == [497, 8129]
    return rates, margins


def source_averages():
    supports = [(0,), (1, 2), (2, 3, 4), (3, 0), (4, 5), (5, 1, 4), (1, 3), (0, 5)]
    rows = [bicycle(names, 100+10*i) for i, names in enumerate((
        [1, 2, 3, 4, 5, 6], [-2, 5, -4, -1, 7, 8], [4, -8, -3, 5, 6, -7]))]
    def read(bits, ss):
        other = prod(bits[j] for j in ss[1:]) if len(ss) > 1 else 0
        return bits[ss[0]] ^ other
    words = [{p: read(bits, ss) for p, ss in enumerate(supports, 1)}
             for bits in product(range(2), repeat=6)]
    assert all(sum(w[p] for w in words) == 32 for p in words[0])
    def check_finner(values, k):
        lhs = sum(prod(x) for x in values)/len(values)
        rhs = prod(sum(x**k for x in col)/len(values) for col in zip(*values))
        assert lhs**k <= rhs
    per_component = []
    all_demands = []
    tests = 0
    for block in rows:
        names = [abs(p) for p, _, _ in block]
        scope = set().union(*(supports[p-1] for p in names))
        per_component.append(scope)
        k = max(sum(i in supports[p-1] for p in names) for i in scope)
        masks, _ = literal_masks([(a, b) for _, a, b in block])
        all_demands.append(masks)
        for d in masks:
            for t in (F(1, 2), F(2, 3)):
                values = [[t**int(bool(d >> j & 1) and w[abs(p)] == (p < 0))
                           for j, (p, _, _) in enumerate(block)] for w in words]
                check_finner(values, k)
                tests += 1
    global_k = max(Counter(i for ss in supports for i in ss).values())
    outer_k = max(Counter(i for ss in per_component for i in ss).values())
    for j in range(32):
        ds = [masks[(j*(2*i+1)+i) % len(masks)] for i, masks in enumerate(all_demands)]
        for t in (F(1, 2), F(3, 4)):
            values = []
            for w in words:
                contributions = Counter()
                for ds_b, block in zip(ds, rows):
                    for i, (p, _, _) in enumerate(block):
                        contributions[abs(p)] += bool(ds_b >> i & 1) and w[abs(p)] == (p < 0)
                values.append([t**contributions[p] for p in sorted(w)])
            check_finner(values, global_k)
            tests += 1
    for t in (F(1, 5), F(2, 3), F(4, 5)):
        values = []
        for w in words:
            costs = []
            for masks, block in zip(all_demands, rows):
                active = sum(1 << i for i, (p, _, _) in enumerate(block) if w[abs(p)] == (p < 0))
                costs.append(min((d & active).bit_count() for d in masks))
            values.append([t**n for n in costs])
        check_finner(values, outer_k)
        tests += 1
    return tests, len(words), global_k, outer_k


def triangle_law():
    # Three Bell pairs. Each observer jointly measures the two-outcome observable
    # (3 Z tensor Z + 4 X tensor I)/5, with its local ordering as indicated.
    edges = list(product(range(2), repeat=3))
    def slots(e):
        a, b, c = e
        return ((a, c), (a, b), (b, c))
    def effect(x, y, outcome):
        diagonal = int(x == y)
        zz = diagonal*(-1)**sum(x)
        flip = int(x == (1-y[0], y[1]))
        return F(5*diagonal+(-1)**outcome*(3*zz+4*flip), 10)
    prob = {}
    for result in product(range(2), repeat=3):
        prob[result] = sum(prod(effect(i, j, z) for i, j, z in zip(slots(x), slots(y), result))
                           for x, y in product(edges, repeat=2))/8
    assert sum(prob.values()) == 1 and min(prob.values()) > 0
    assert all(sum(w for z, w in prob.items() if z[i]) == F(1, 2) for i in range(3))
    assert sum(w*(-1)**(z[0]+z[1]) for z, w in prob.items()) == F(16, 25)
    assert sum(w*(-1)**sum(z) for z, w in prob.items()) == F(27, 125)
    choices = [(F(1), F(1, 4)), (F(1), F(2, 3)), (F(2, 5), F(1)), (F(0), F(1)), (F(1), F(0))]
    n = 0
    for fs in product(choices, repeat=3):
        lhs = sum(w*prod(f[x] for f, x in zip(fs, z)) for z, w in prob.items())
        assert lhs**2 <= prod((a*a+b*b)/2 for a, b in fs)
        n += 1
    return n, [str(v) for v in prob.values()]


if __name__ == "__main__":
    print("Certified whole-word exponents and local excess costs", numerical_bounds())
    print("Signed local, pivot and component source checks", source_averages())
    print("Independent Bell-pair contractions and product moments", triangle_law())
