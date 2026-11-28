"""Check conflicting local records and product occupation gradients exactly."""

from fractions import Fraction as Q
from itertools import product


def ring(size):
    clauses = []
    for i in range(size):
        x, y, z, w = (4*i+j+1 for j in range(4))
        successor = 4*((i+1) % size)+1
        clauses.extend(((x, y, z), (-x, y, z), (x, successor, w)))
    return clauses


def passes(row, signs):
    return len({signs[abs(v)] * (1 if v > 0 else -1) for v in row}) > 1


def records(rows):
    entries = []
    for i, row in enumerate(rows):
        vertices = tuple(abs(v) for v in row)
        for local in product((-1, 1), repeat=3):
            values = dict(zip(vertices, local))
            if passes(row, values):
                entries.append((i, values))
    neighbors = [set() for _ in entries]
    for j, (row, values) in enumerate(entries):
        for k, (other, alternative) in enumerate(entries[:j]):
            if row == other or any(v in alternative and alternative[v] != x
                                   for v, x in values.items()):
                neighbors[j].add(k)
                neighbors[k].add(j)
    return entries, neighbors


def selected(entries, word):
    return {j for j, (_, data) in enumerate(entries) if all(word[v] == x for v, x in data.items())}


def check_fields(degree, blockers, occupied):
    # Exact per-term one-bit expected energy differences in the positive gauge:
    # conflict J(p_neighbor-p_ref), lock J(1-p_selector-p_ref),
    # and each reward p_ref-p_reward. The net perturbing wall field is <=1.
    R = 128
    J = 8*R
    eta = Q(1, 2**18)
    if occupied:
        assert blockers == 0
        largest = J*degree*eta + J*eta - R*(Q(1, 4)-eta) + 1
        assert largest <= -25
    else:
        assert blockers >= 1
        smallest = J*(blockers*(1-eta)-degree*eta) - J*eta - R*Q(3, 4) - 1
        assert smallest >= 25


if __name__ == "__main__":
    counts = [0]*3
    for size in (3, 4, 5):
        rows = ring(size)
        entries, neighbors = records(rows)
        for directions in product((-1, 1), repeat=size):
            word = {4*i+k+1: (s if k < 3 else -s)
                    for i, s in enumerate(directions) for k in range(4)}
            active = selected(entries, word)
            assert len(active) == 2*len(rows)//3
            for v, adjacent in enumerate(neighbors):
                blockers = len(adjacent & active)
                assert (v in active) == (blockers == 0)
                check_fields(len(adjacent), blockers, v in active)
                counts[2] += 1
            solved = dict(word)
            for i in range(size):
                trial = dict(word)
                y = 4*i+2
                trial[y] *= -1
                new = selected(entries, trial)
                assert len(active-new) == 1 and len(new-active) == 2
                solved[y] *= -1
                counts[1] += 1
            assert all(passes(row, solved) for row in rows)
            counts[0] += 1
    print("Maximal patterns, native repairs, interval occupation fields:", *counts)
