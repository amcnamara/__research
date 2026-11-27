"""Exact pentagonal-prism laws, syndrome regressions and grouped signed Fourier costs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from face_score_rank import mesh, prism
from selecting_nonseparating_matchings import edge, matchings, neighbors


def pole():
    faces = prism(5)
    sites, edges, _, _ = mesh(faces)
    adj = neighbors(edges, sites)
    terminals = sorted(adj[0])
    assert terminals == [1, 4, 5]
    tables = {}
    for mask in (1, 2, 4, 7):
        rest = set(sites) - {0} - {u for j, u in enumerate(terminals) if mask >> j & 1}
        rows = []
        for matching in matchings(adj, rest):
            def parity(face):
                ring = faces[face]
                return sum(edge(a, b) in matching for a, b in zip(ring, ring[1:] + ring[:1])) % 2
            rows.append((parity(3), parity(5), parity(1)))  # S1,S3,bottom cap
        tables[mask] = rows
    for m, rows in tables.items():
        target = [q for a, b, q in rows if a == b == 0]
        assert sorted(target) == ([0, 0, 1, 1] if m == 4 else [])
    assert sum(q for _, _, q in tables[4]) == 3 and len(tables[4]) == 5
    return tables


def physical_regression():
    tables = pole()
    sites = range(4)
    old_edges = list(combinations(sites, 2))
    old_matching = {(0, 1), (2, 3)}
    inc = {}
    for v in sites:
        spoke, = [e for e in old_matching if v in e]
        inc[v] = sorted(e for e in old_edges if v in e and e != spoke) + [spoke]
    joint = Counter()
    for mask in range(1 << len(old_edges)):
        selected = {e for j, e in enumerate(old_edges) if mask >> j & 1}
        state = [sum(1 << j for j, e in enumerate(inc[v]) if e in selected) for v in sites]
        if any(m not in tables for m in state):
            continue
        for rows in product(*(tables[m] for m in state)):
            evidence = sum(((a | (b << 1)) << (2*j)) for j, (a, b, _) in enumerate(rows[1:]))
            local_bit, _, query = rows[0]
            joint[evidence, local_bit, query] += 1
    total = sum(joint.values())
    emitted = sum(n for (e, _, _), n in joint.items() if not e)
    assert 0 < Fraction(emitted, total) <= Fraction(4, 5)**3

    def moment(a, use_bit, use_query):
        return sum(n * (-1)**((e & a).bit_count() + use_bit*t) * (q if use_query else 1)
                   for (e, t, q), n in joint.items())
    # Six neighbor bits form a constant prefilter; inside that cylinder use {1,(-1)^S1}.
    G0, G1, d0, d1 = [Fraction(sum(moment(a, t, q) for a in range(64)), 64)
                      for t, q in [(0, 0), (1, 0), (0, 1), (1, 1)]]
    alpha = (G0*d0 - G1*d1)/(G0**2-G1**2)
    beta = (G0*d1 - G1*d0)/(G0**2-G1**2)
    assert (d0/G0, alpha+beta, alpha-beta) == (Fraction(3, 5), Fraction(1, 2), 1)
    return total, emitted, d0/G0, alpha+beta, alpha-beta


def walsh(values):
    out = list(values)
    h = 1
    while h < len(out):
        for i in range(0, len(out), 2*h):
            for j in range(i, i+h):
                x, y = out[j], out[j+h]
                out[j], out[j+h] = x+y, x-y
        h *= 2
    return out


def grouped_cost():
    m, k = 6, 5
    n, gain = 1 << m, 1 << k
    q = [sum(((x >> i)&3) == 3 for i in range(0, m, 2)) % 2 for x in range(n)]
    spaces = {tuple(x for x in range(n) if not ((a&x).bit_count()%2 or (b&x).bit_count()%2))
              for a in range(n) for b in range(a, n)}
    tested = 0
    for target_true, z in [(0, 1), (7, 8)]:
        for allowed in spaces:
            assert len(allowed) >= 16 and set(q[x] for x in allowed if x) == {0, 1}
            counts = [0]*n
            success = [0]*n
            for x in allowed:
                counts[x] = gain*z if x else z
                success[x] = counts[x]*q[x] if x else target_true
            C, D = walsh(counts), walsh(success)
            assert sum(abs(v) for v in C) >= n*gain*z
            # Include common-random-number control at the exact conditional answer.
            for p, den in [(0, 1), (1, 1), (1, 2), (target_true, z)]:
                assert sum(abs(den*y-p*x) for x, y in zip(C, D)) >= n*gain*z*max(p, den-p)
            assert sum(C) == n*z and sum(D) == n*target_true
            tested += 1
    return len(spaces), tested


if __name__ == "__main__":
    print("36-site K4 extension, matchings, compatible, conditional probabilities", *physical_regression())
    print("distinct rank-at-most-two restrictions on six selectors, YES/NO Fourier tests", *grouped_cost())
