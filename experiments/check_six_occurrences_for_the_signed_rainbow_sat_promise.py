"""Enumerate the triangle-factor choices and rescore the six-use cubic images."""

from collections import Counter
from itertools import combinations, permutations, product

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import (
    boolean_score, color_score, complete_native, word_masks,
)
from compiling_cubic_exact_one_to_signed_rainbow_sat import COLORS, fits, port_pattern
from six_occurrences_for_the_signed_rainbow_sat_promise import PORT, compile_six, sparse_template


def independent_transversals():
    edges, rows, lines = sparse_template()
    core = set(edges[:108])
    def free(selected):
        return all(tuple(sorted((x, y))) not in core for x, y in combinations(selected, 2))
    choices = {frozenset(t) for t in product(*lines) if free(t)}
    slices = {frozenset(v for line in lines for v in line if v[i] == c)
              for i, c in product(COLORS, repeat=2)}
    assert len(choices) == len(slices) == 9 and choices == slices
    for index, color in product(COLORS, repeat=2):
        # Check *every* literal row on all assignments extending a winning slice.
        forced = set(port_pattern(edges, index, color))
        assert all(any(lit in forced for lit in row) for row in rows)
    return 3**len(lines), len(choices)


def exact_elimination(instance):
    edges, _, _ = sparse_template()
    shared = set(s for port in instance.ports.values() for s in port)
    options = []
    for names in instance.names:
        local = []
        for k, c in product(COLORS, repeat=2):
            fixed = [names[abs(x)-1] * (1 if x > 0 else -1) for x in port_pattern(edges, k, c)]
            local.append(word_masks(tuple(f for f in fixed if abs(f) in shared)))
        options.append(local)
    def visit(i, p, n):
        if i == len(options):
            return 1
        return sum(visit(i+1, p|a, n|b) for a,b in options[i] if not (p&b or a&n))
    return visit(0,0,0)


def check():
    edges, rows, _ = sparse_template()
    counts = Counter(abs(lit) for row in rows for lit in row)
    assert all(len({abs(lit) for lit in row}) == 3 for row in rows)
    assert len(rows) == len({frozenset(r) for r in rows}) == 210
    assert max(counts.values()) == 6 and all(counts[i] == 2 for i in range(109,124))
    assert all(len({edges[abs(lit)-1][lit < 0][k] for lit in row}) == 3
               for k in COLORS for row in rows)
    print("literal site histogram", sorted(Counter(counts.values()).items()), flush=True)
    print("factor choices and independent transversals", independent_transversals(), flush=True)
    for m in (4,6):
        old = tuple(tuple((i+j)%m for j in COLORS) for i in range(m))
        printout = compile_six(old)
        raw = tuple(printout.clauses())
        paid = Counter(abs(lit) for row in raw for lit in row)
        assert max(paid.values()) == 6 and len(paid) == 113*m and len(raw) == 210*m
        compatible = exact_elimination(printout)
        assert compatible == (0 if m == 4 else 9)
        native = ()
        if m == 6:
            source = {i: int(i%3 == 0) for i in range(m)}
            coloring = printout.honest_arcs(source)
            assert len(coloring) == len(paid) and color_score(raw, coloring) == 0
            for perm in permutations(COLORS):
                word = {i: int(perm[a] < perm[b]) for i,(a,b) in coloring.items()}
                assert boolean_score(raw, word) == 0 and printout.decode(word) == source
            native = tuple(complete_native(raw, word, dec) for dec in (False, True))
            assert all(x[2] == 0 for x in native)
        print("cubic image", m, len(raw), sorted(Counter(paid.values()).items()), compatible, native)
    patterns = list(product(range(2), repeat=5))
    codes = [{b for b in patterns if any(fits(port_pattern(PORT,t,c),b) for c in COLORS)}
             for t in (0,1)]
    assert not codes[0].intersection(codes[1])


if __name__ == "__main__":
    check()
