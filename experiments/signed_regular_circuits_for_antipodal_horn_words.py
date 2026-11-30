"""Recover the marked regular component and buy an actual odd nomination word."""

from collections import defaultdict
import os
import subprocess

from balanced_incidence_projective_packing import balanced_incidence
from graphic_row_syndromes_on_signed_pivot_clauses import indices
from marked_cographic_syndromes_on_antipodal_horn_regions import paid_orientation_word, priced_nomination_word
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns


def marked_component(columns):
    standard, _ = standard_columns(columns)
    incident = defaultdict(list)
    for j, col in enumerate(standard):
        for i in indices(col):
            incident[i].append(j)
    rows = set()
    seen = {len(columns)-1}
    todo = list(seen)
    while todo:
        j = todo.pop()
        for i in indices(standard[j]):
            if i not in rows:
                rows.add(i)
                for neighbor in incident[i]:
                    if neighbor not in seen:
                        seen.add(neighbor)
                        todo.append(neighbor)
    labels = sorted(seen)
    matrix = [[standard[j] >> i & 1 for j in labels] for i in sorted(rows)]
    return labels, matrix


def labelled_tu_signing(matrix):
    size = len(matrix[0])
    data = [f"{len(matrix)} {size}"]+[" ".join(map(str, row)) for row in matrix]
    command = [os.environ.get("CMR_CAMION", "cmr-camion"), "-", "-S", "-"]
    run = subprocess.run(command, input="\n".join(data)+"\n", text=True, capture_output=True, check=True)
    shape, *signed = [list(map(int, line.split())) for line in run.stdout.splitlines() if line.strip()]
    if shape != [len(matrix), size] or [[abs(v) for v in row] for row in signed] != matrix:
        raise ArithmeticError("the signed matrix changed the input labels or binary support")
    rows = [[sign*(j+1) for j,sign in enumerate(row) if sign] for row in signed]
    return signed if balanced_incidence(rows, size) else None


def certified_lp_support(signed, costs):
    """Use a bounded LP call, then certify primal binary feasibility and integer dual optimality."""
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError:
        return None

    if max(costs).bit_length() > 48:
        return None
    matrix = np.array(signed, dtype=float)
    columns = matrix[:, :-1]
    lp = linprog(costs+costs, A_eq=np.column_stack((columns, -columns)), b_eq=matrix[:, -1],
                 bounds=(0, None), method="highs-ds", options={"maxiter": 8*(1+matrix.size)**2})
    if not lp.success:
        return None
    n = len(costs)
    support = [i for i in range(n) if round(lp.x[i]-lp.x[n+i]) % 2]
    if any((sum(row[j] for j in support)-row[-1]) % 2 for row in signed):
        return None
    dual = [round(v) for v in lp.eqlin.marginals]
    if any(abs(sum(row[i]*y for row,y in zip(signed, dual))) > w for i,w in enumerate(costs)):
        return None
    value = sum(row[-1]*y for row,y in zip(signed, dual))
    return support if sum(costs[i] for i in support) == value else None


def integral_cost_feasible(signed, costs, kept, budget):
    """Exact fallback for explicitly counted weights. Check a cost-bounded TU box section."""
    n = 2*len(kept)
    if not n:
        return all(row[-1] == 0 for row in signed)
    weights = [costs[i] for i in kept]*2
    tests = []
    for row in signed:
        coefficients = [row[i] for i in kept]
        doubled = coefficients+[-v for v in coefficients]
        tests.extend(((doubled, row[-1]), ([-v for v in doubled], -row[-1])))
    tests.append((weights, budget))
    # A square minor with the cost row is bounded by its l1 norm. Expanding
    # a final common-violation column gives the reciprocal gap below.
    gap_inverse = 2*(n+1)*max(1, sum(weights))
    scale = gap_inverse*max(sum(v*v for v in a) for a,_ in tests)
    point = [0]*n
    for _ in range(n*scale*gap_inverse+1):
        for a, rhs in tests:
            if (sum(c*x for c,x in zip(a, point))-scale*rhs)*gap_inverse > scale:
                point = [max(0, min(scale, x-c)) for x,c in zip(point, a)]
                break
        else:
            return True
    return False


def regular_support(columns, weights):
    labels, matrix = marked_component(columns)
    if len(labels) <= 1:
        return None
    signed = labelled_tu_signing(matrix)
    if signed is None:
        return None
    costs = [weights[i] for i in labels[:-1]]
    chosen = certified_lp_support(signed, costs)
    if chosen is None:
        # The mark is not a coloop in this connected component and has an
        # integral circuit. Recover a minimum support by deleting coordinates.
        chosen = list(range(len(costs)))
        low, high = 0, sum(costs)
        while low < high:
            mid = (low+high)//2
            if integral_cost_feasible(signed, costs, chosen, mid):
                high = mid
            else:
                low = mid+1
        for i in tuple(chosen):
            remaining = [j for j in chosen if j != i]
            if integral_cost_feasible(signed, costs, remaining, low):
                chosen = remaining
        if sum(costs[j] for j in chosen) != low:
            raise ArithmeticError("the minimum-cost face did not produce a circuit through the mark")
    return [labels[j] for j in chosen]


def marked_regular_word(price):
    return paid_orientation_word(price, regular_support)


def regular_nomination_word(tables, *, rows=None):
    return priced_nomination_word(tables, rows, marked_regular_word)
