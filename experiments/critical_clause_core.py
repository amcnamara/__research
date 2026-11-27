"""Exact finite controls for the ordinary-CNF matching and capped-count bounds."""

from collections import deque
from itertools import combinations, product
from random import Random


def sites(row):
    return {abs(literal)-1 for literal in row}


def passes(row, word):
    return any(bool(word & (1 << (abs(literal)-1))) == (literal > 0) for literal in row)


def models(rows, domain):
    domain = sorted(domain)
    out = []
    for pattern in range(1 << len(domain)):
        word = sum(((pattern >> j) & 1) << i for j, i in enumerate(domain))
        if all(passes(row, word) for row in rows):
            out.append(word)
    return out


def matching_core(rows, domain):
    incidence = [sites(row) for row in rows]
    matched = {}

    def augment(e, visited):
        for i in sorted(incidence[e] - visited):
            visited.add(i)
            if i not in matched or augment(matched[i], visited):
                matched[i] = e
                return True
        return False

    for e in range(len(rows)):
        augment(e, set())
    clauses = set(range(len(rows)))-set(matched.values())
    reached = set()
    todo = deque(clauses)
    while todo:
        e = todo.popleft()
        for i in incidence[e] - reached:
            assert i in matched
            reached.add(i)
            other = matched[i]
            if other not in clauses:
                clauses.add(other)
                todo.append(other)
    fixed = 0
    for i, e in matched.items():
        if e not in clauses:
            assert i not in reached
            fixed |= ((i+1) in rows[e]) << i
    return len(rows)-len(matched), sorted(clauses), reached, fixed, set(domain)-set(matched)


def restrict(rows, i, bit):
    good = (i+1)*(1 if bit else -1)
    return tuple(tuple(lit for lit in row if lit != -good) for row in rows if good not in row)


def capped(rows, domain, cap):
    # Callers guarantee a model. The mathematical algorithm uses Szeider where
    # this finite control calls the truth-table oracle to classify a child.
    k = len(rows)-len(domain)
    out = []

    def visit(current, remaining, prefix):
        delta = matching_core(current, remaining)[0]
        assert len(current)-len(remaining) <= k
        if delta > k + cap.bit_length()-1:
            return True
        lits = {v for row in current for v in row}
        mixed = next((i for i in sorted(remaining) if i+1 in lits and -i-1 in lits), None)
        if mixed is None:
            def unate(sub, rem, word):
                if any(not row for row in sub):
                    return False
                if not rem:
                    out.append(word)
                    return len(out) > cap
                i = min(rem)
                return any(unate(restrict(sub, i, bit), rem-{i}, word | (bit << i))
                           for bit in (0, 1))
            return unate(current, remaining, prefix)
        for bit in (0, 1):
            child, rem = restrict(current, mixed, bit), remaining-{mixed}
            assert matching_core(child, rem)[0] <= delta+1
            if models(child, rem) and visit(child, rem, prefix | (bit << mixed)):
                return True
        return False

    overflow = visit(rows, set(domain), 0)
    return None if overflow else sorted(out)


def projected_tree_deficiency(rows, domain):
    by_var = {i: [[], []] for i in domain}
    for e, row in enumerate(rows):
        for lit in row:
            by_var[abs(lit)-1][int(lit>0)].append(e)
    edges = {i: (neg[0], pos[0]) for i, (neg, pos) in by_var.items()
             if len(neg) == len(pos) == 1 and neg[0] != pos[0]}
    adjacency = [[] for _ in rows]
    for left, right in edges.values():
        adjacency[left].append(right)
        adjacency[right].append(left)
    seen, output = set(), []
    for first in range(len(rows)):
        if first in seen:
            continue
        comp, todo = [first], [first]
        seen.add(first)
        while todo:
            v = todo.pop()
            for w in adjacency[v]:
                if w not in seen:
                    seen.add(w)
                    comp.append(w)
                    todo.append(w)
        if sum(len(adjacency[v]) for v in comp) == 2*(len(comp)-1):
            output.append(tuple(sorted({lit for v in comp for lit in rows[v]
                                        if abs(lit)-1 not in edges})))
    return matching_core(output, set(domain)-set(edges))[0], output


def validate(rows, n):
    domain = set(range(n))
    delta, core, core_vars, fixed, free = matching_core(rows, domain)
    actual = models(rows, domain)
    assert len(free) == delta-(len(rows)-n)
    base = models([rows[e] for e in core], core_vars)
    assert (bool(base), delta) == (bool(actual), len(core)-len(core_vars))
    for w in base:
        for z in models([], free):
            assert (w | fixed | z) in actual
    if actual:
        assert delta <= len(rows)-n+len(actual).bit_length()-1
        for cap in (1, 2, 4, 8):
            expected = sorted(actual) if len(actual)<=cap else None
            assert capped(rows, domain, cap) == expected
    assert projected_tree_deficiency(rows, domain)[0] == delta
    return bool(actual)


def main():
    count = sat = 0
    # Exhaust all formulas made of small subsets of the eight directed clauses.
    candidates = ((1,), (-1,), (2,), (-2,), (1, 2), (1, -2), (-1, 2), (-1, -2))
    for size in range(9):
        for sub in combinations(candidates, size):
            sat += validate(sub, 2)
            count += 1
    rng = Random(141)
    for n in (3, 4, 5):
        for _ in range(115):
            rows = []
            for _ in range(rng.randrange(0, 3*n+1)):
                support = rng.sample(range(n), rng.randrange(1, min(n, 4)+1))
                rows.append(tuple((i+1)*rng.choice((-1, 1)) for i in support))
            sat += validate(rows, n)
            count += 1
    print('Matching and contraction controls:', count, 'including satisfiable:', sat)

    source = ((1, 2), (-1, 2), (1, -2))
    for add in ((), ((-1, -2),)):
        formula = source+add
        # Selector 3=0 pins both inputs to zero; selector 3=1 enables the source.
        sentinel = tuple((-3,)+tuple(row) for row in formula)+((3, -1), (3, -2))
        assert len(models(sentinel, range(3))) == 1+len(models(formula, range(2)))
        assert (capped(sentinel, range(3), 1) is None) == bool(models(formula, range(2)))

    for side in (3, 5, 8):
        cells = side*side
        src = []
        for i, j in product(range(side), repeat=2):
            a = 1+i*side+j
            b = 1+i*side+(j+1)%side
            c = 1+((i+1)%side)*side+j
            d = 1+((i+1)%side)*side+(j+1)%side
            for k in range(2):
                private = cells+2*(a-1)+k+1
                src.extend([(-a, b, private), (c, d, -private)])
        assert len({tuple(sorted(sites(row))) for row in src})==len(src)
        n = 3*cells
        first = matching_core(src, range(n))[0]
        second, residual = projected_tree_deficiency(src, range(n))
        final = matching_core(list(set(residual)), range(cells))[0]
        assert (first, second, final)==(cells, cells, 0)
        print('Grid side, initial deficiency, after contraction and deduplication:', side, first, second, final)


if __name__ == '__main__':
    main()
