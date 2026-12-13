"""Price the unconditioned moment test on all original numbered records.

For a fixed mode each label is a function at one of the four vertices.
Distinct vertices share one uniformly random edge symbol. On one vertex
the projections onto centered functions of distinct symbols are orthogonal.
"""
from itertools import product
from collections import Counter
from coprime_charges_on_the_protected_cubic_sat_syndrome import EDGES, Sectors, ports


def gram(p, tag, q):
    """Squared norms use weights 1/q², 1/q, 1 for these scaled vectors."""
    owners = [v for v in p.owner[1:] for _ in range(2)]+[v for v in p.where for _ in range(7)]
    tabs = p.local_choices(q, tag)
    bits = [{e: [next(c for c, x in enumerate(p.real[q][e]) if row[x])
                 for row in tabs[v]] for e in ports(v)} for v in range(4)]
    types = Counter((v, tuple(int(z.items() <= a.items()) for a in tabs[v]))
                    for v, z in zip(owners, p.labels(), strict=True))
    assert sum(types.values()) == 1887
    vec = {}
    for v, row in types:
        mu = sum(row)
        h = {(e, c): q*sum(b for b, a in zip(row, vals) if a == c)-mu
             for e, vals in bits[v].items() for c in range(q)}
        rem = [q*q*b-mu-sum(h[e, vals[j]] for e, vals in bits[v].items())
               for j, b in enumerate(row)]
        vec[v, row] = [mu*q*q]+[q*h.get((e, c), 0) for e in EDGES for c in range(q)] + [
            int(s == v)*z for s in range(4) for z in rem]
    count = 0
    for (v, r), (w, u) in product(types, repeat=2):
        if v == w:
            joint = q*sum(i*j for i, j in zip(r, u))
        else:
            e = tuple(sorted((v, w)))
            joint = sum(i*j for i, x in zip(r, bits[v][e])
                        for j, y in zip(u, bits[w][e]) if x == y)
        a, b = vec[v, r], vec[w, u]
        dot = a[0]*b[0]//q**2 + sum(
            x*y//(q if k <= q*len(EDGES) else 1)
            for k, (x, y) in enumerate(zip(a[1:], b[1:]), 1))
        assert dot == joint*q**3
        count += types[v, r]*types[w, u]
    assert count == 1887**2 and len(types) == {2:36, 3:152}[q]
    print('mode, tag, label functions, ordered pairs', q, tag, len(types), count)


def test():
    for bit in range(2):
        p = Sectors(bit)
        assert (p.n, len(p.rows)) == (114, 237)
        for q in (2, 3):
            gram(p, 1-bit, q)


if __name__ == '__main__':
    test()
