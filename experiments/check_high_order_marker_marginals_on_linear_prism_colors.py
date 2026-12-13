"""Match all lower-order boundary laws while changing a marked continuation.

The two pieces are exact-one instances on recovered labelled edges. Enumerate
the matching variables themselves. Only the two endpoint partitions and the
private odd colors are given to the independent SAT check.
"""
from collections import Counter
from itertools import chain, combinations, count

import z3

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from check_marker_marginals_across_repeated_color_joins import check_linear
from linear_positive_triples_on_a_programmable_prism import Split, linear, sorted_row
from three_shore_sat_matching_by_independent_color_parities import ranked_matching


def piece(k, sign):
    """None gives the test piece, 0 and 1 the two continuations."""
    assert k >= 2 and sign in (None, 0, 1)
    labels = count(1)
    t, f = next(labels), next(labels)
    rails = [(next(labels), next(labels), f) for _ in range(k+1)]
    rows = rails + [(t, f, f)]
    off, _, _ = rails[0]
    if sign is None:
        rows.extend((t, x, f) for _, x, _ in rails[1:])
        rows.append((off, next(labels), next(labels)))
    else:
        rows.extend((off, x, next(labels)) for _, x, _ in rails[1:])
        # Variable names for the running complement of the prefix parity.
        neg = rails[1][0]
        for j in range(2, k+1):
            out = (off if sign else t) if j == k else next(labels)
            a, b, c = next(labels), next(labels), next(labels)
            rows.extend(((neg, a, b), (rails[j][0], b, c), (out, a, c)))
            neg = out
    inner = Split(tuple(rows)*2).program
    assert linear(inner.circuit().clauses)
    triples = [sorted_row(row, inner.default, inner.marker)
               for part in inner.parts() for row in part]
    outer = Split(triples, by_color=True).program
    assert outer.advances(3) and linear(outer.circuit().clauses)
    holes = tuple(9*i+1 for i in range(k+1))
    dirty = set()
    for cycle in outer.cycles():
        hit = set(cycle).intersection(holes)
        if hit:
            assert len(hit) == 1
            dirty.update(cycle)
    assert len(dirty) == 3*len(holes)
    assert len({i//3 for i in dirty}) == len(dirty)
    return outer, holes


def enumerate_piece(p, holes):
    """Block the entire matching on every solution, including nonport bits."""
    s = z3.Solver()
    var = [None] + z3.Bools(" ".join(f"e{i}" for i in range(9*p.m)))
    for a, part in enumerate(p.parts()):
        for i, row in enumerate(part):
            if a == 2 and i in holes:
                continue
            u, v, w = [var[j] for j in row]
            if a == 2:
                s.add(z3.Xor(z3.Xor(u, v), w))
            else:
                s.add(z3.Or(u, v, w), z3.Or(~u, ~v), z3.Or(~v, ~w), z3.Or(~w, ~u))
    found = []
    final = p.parts()[2]
    while True:
        status = s.check()
        if status == z3.unsat:
            break
        assert status == z3.sat
        m = s.model()
        selected = {j for j in range(1, len(var)) if z3.is_true(m[var[j]])}
        assert len(selected) == 3*p.m
        assert all(len(selected.intersection(row)) == 1 for row in final)
        states = tuple(tuple(int(j in selected) for j in final[i]) for i in holes)
        assert set(states) <= {(1, 0, 0), (0, 1, 0)}
        ports = sum(x << j for j, (x, _, _) in enumerate(states))
        assert bool(ports & 1) == (p.marker in selected)
        word = sum(1 << (j-1) for j in selected)
        found.append((ports, word))
        # Each matching has the same size. A different one must drop a label.
        s.add(z3.Or(*(~var[j] for j in selected)))
    assert (0, p.default) in found
    return found


def connect(left, right, holes):
    n = 9*left.m
    first, second = left.parts(), right.parts()
    rows = [list(part) + [tuple(j+n for j in row) for row in tail]
            for part, tail in zip(first, second, strict=True)]
    for i in holes:
        j = len(first[2])+i
        a, b, c = rows[2][i]
        d, e, f = rows[2][j]
        rows[2][i], rows[2][j] = (a, e, f), (d, b, c)
    assert linear(list(chain.from_iterable(rows)))
    incidence = [{v: i for i, row in enumerate(part) for v in row} for part in rows]
    width = n+9*right.m
    data = tuple(tuple(m[v] for m in incidence) for v in range(1, width+1))
    default = left.default | (right.default << n)
    lifted = check_linear(data, left.marker-1, {i for i in range(width) if default >> i & 1})
    return data, lifted


def contact_counts(k, entries):
    # For each crossing color record what the right piece occupies.
    return Counter(sum((1 if ports >> j & 1 else 2) << (2*j)
                       for j in range(k+1)) for ports, _ in entries)


def compare_marginals(k, distributions):
    def projected(counts, contacts):
        mask = sum(1 << j for j in contacts)
        out = Counter()
        for b, mass in counts.items():
            out[b & mask] += mass
        return out
    checks = 0
    for r in range(k):
        for subset in combinations(range(2*k+2), r):
            a, b = [projected(d, subset) for d in distributions]
            assert a == b
            checks += 1
    a, b = [projected(d, range(2, 2*k+2, 2)) for d in distributions]
    assert a != b and a[0] == 2 and b[0] == 1
    return checks


def test(k):
    left, holes = piece(k, None)
    a = enumerate_piece(left, holes)
    assert Counter(port for port, _ in a) == {0: 1, 1: 2}
    answers, distributions, programs, ranks = [], [], [], []
    for sign in (0, 1):
        right, check = piece(k, sign)
        assert check == holes
        b = enumerate_piece(right, holes)
        assert Counter(port for port, _ in b) == Counter([0] + [
            2*y+1 for y in range(1 << k) if y.bit_count() % 2 == sign])
        distributions.append(contact_counts(k, b))
        data, split = connect(left, right, holes)
        # These two callers ask for one matching, not the weighted law.
        direct = ranked_matching(len(data)//3, data)
        assert direct.status == "rank cap"
        affine = component_matching(len(data)//3, data)
        assert affine.status == "nonaffine or over cap" and affine.rank == 4
        ranks.append(direct.rank)
        programs.append(split.program)
        completions = set()
        for u, x in a:
            for v, y in b:
                joined = x | (y << (9*left.m))
                assert all(sum(joined >> (j-1) & 1 for j in row) == 1
                           for row in split.rows) == (u == v)
                if u == v:
                    image = split.lift(joined)
                    assert split.decode(image) == joined and (image >> 3 & 1) == u
                    completions.add(image)
        totals = tuple(sum((w >> 3 & 1) == t for w in completions) for t in range(2))
        assert totals == (1, 2-2*sign)
        answers.append(totals)
    p, q = programs
    assert p.default == q.default and p.marker == q.marker == 4
    changes = sum(x != y for x, y in zip(p.successor, q.successor, strict=True))
    assert changes == 24 and len(data) == 1134*k+324
    return k, len(data), len(b), compare_marginals(k, distributions), changes, answers, ranks


if __name__ == "__main__":
    print("order, labels, right matchings, agreeing marginals, successor changes, totals, ranks")
    for k in (2, 3, 4, 5):
        print(test(k))
