"""Literal clause and compressed field checks of both projected-slice radii."""

from itertools import product

from check_protected_offsets_by_full_binary_prism_tensors import (
    Space, count_image, gate_space, residue,
)
from normalized_cubic_slices_on_a_signed_three_sat_input import (
    EDGES, Program, Pseudo, bits, holds,
)
from reading_a_forced_bit_in_the_phase_of_an_affine_sat_file import linear_basis
from tagged_rings_for_exact_affine_prism_switches import parity


def qsize(n):
    q = 4
    while q < 64*n:
        q *= 4
    return q


def selection(p, view, w):
    z = p.genuine(w)
    assert all(holds(row, z) for row in p.rows)
    v = sum(1 << i for i, r in enumerate(view.names)
            if all(z[j] == b for j, b in r.items()))
    assert all((v & h).bit_count() == 1 for h in view.by_block)
    return v


def active(row):
    # Every real edge has one name set and the shifted symbol is forced.
    # Count both marker choices on every such word with actual clause tests.
    found = []
    for b, y, colors in product(range(2), range(2), product(range(3), repeat=6)):
        table = dict(zip(EDGES, colors))
        vals = {}
        for i in range(4):
            vals.update(row.local(i, table, y, b))
        if all(holds(clause, vals) for clause in row.rows):
            found.append((b, y, colors))
    assert found == [(0, row.forced, (0,)*6)]
    return found


def encoder_rows(length, q, z):
    t = q.bit_length()-1
    mod = next(g for g in range(q+1, 2*q, 2)
               if all(residue(g,h) for h in range(2, 1 << (t//2+1))))
    power = 1
    rows = [0]*t
    for i in range(length):
        for j in bits(power):
            rows[j] |= 1 << i
        value = 0
        for j in bits(z):
            value ^= power << j
        power = residue(value, mod)
    return rows


def hyperplane(length, a):
    q = qsize(length)
    assert encoder_rows(length, q, 0)[0] == 1
    assert encoder_rows(length, q, 1)[0] == (1 << length)-1
    assert parity(a) and (a & 1)
    zero = []
    for z in range(q):
        rows = encoder_rows(length, q, z)
        witness = next((v for v in rows if parity(v & a)), None)
        for v in rows:
            zero.append((v ^ witness) if parity(v & a) else v)
        if (z+1) % 64 == 0:
            rank = len(linear_basis(zero))
            if rank == length-1:
                break
    assert rank == length-1 and not any(parity(v & a) for v in zero)
    assert len(linear_basis(zero+[1])) == length
    return q, z+1, rank


def encoded_weight(mask, q):
    # Number of roots of the actual selector polynomial, including zero,
    # equals degree gcd(selector, X^q-X). Compute powers by binary squaring.
    x = 2
    for _ in range(q.bit_length()-1):
        x = residue(sum(1 << (2*j) for j in bits(x)), mask)
    p = x ^ 2
    while p:
        mask, p = p, residue(mask, p)
    degree = mask.bit_length()-1
    return (q-degree)*(q//2)


def defaults():
    for forced in (0, 1):
        pattern = Program(forced)
        active(pattern)
        q = None
        views = [Pseudo(pattern, b) for b in (0, 1)]
        for tag, v in enumerate(views):
            stats = v.stats()
            assert stats[-1] == 21
            marker = v.groups[1][1]
            assert not v.masks[0] and (v.diagonal() >> marker) & 1 == tag
            assert not any(v.fiber(0, m)[1] for m in v.masks)
            assert not any(v.fiber(m, 0)[1] for m in v.masks)
            # x=e_0 contributes a zero contraction in each false witness.
            a = selection(pattern, v, ())
            assert (a >> marker) & 1 == forced
            if q is None:
                q, points, rank = hyperplane(len(v.names), a)
                wt = encoded_weight(a, q)
                assert 63*q*q <= 128*wt <= 64*q*q
            assert len(v.groups) % 2 == 1
            print("Unique, pseudo, labels, fibers, Q, sampled points, ranks, true weights",
                  forced, tag, len(v.names), stats, q, points, (rank,rank+1), (wt**2,wt**3))
        assert (views[0].diagonal() ^ views[1].diagonal()) >> marker & 1


def clause(mask):
    return tuple(-i if mask >> (i-1) & 1 else i for i in (1, 2, 3))


def subspace(tag):
    n = 9
    rows = [clause(s) for s in range(1, 8)]+[(i, 1, 2) for i in range(4, n+1)]
    p = Program(tag, n, rows)
    solutions = []
    for a in product(range(2), repeat=n):
        z = p.genuine(a)
        if all(holds(c, z) for c in p.rows):
            solutions.append(a)
    assert len(solutions) == 1
    view = Pseudo(p, 1-tag)
    vectors = []
    for w in [0]+[1 << i for i in range(n)]:
        cells = tuple((w >> j) & 1 for j in range(n))
        # With the mode on, change any original input. The guard gates
        # still output one and every old clause has its active guard.
        vals = p.local(0, dict(zip(EDGES, (1, 0, 0, 0, 0, 0))), 1-tag, 1, cells)
        for row,site in zip(p.rows,p.where):
            if site == 0:
                assert holds(row, vals)
        vectors.append(sum(1 << j for j in p.inputs if vals[j]))
    assert len(linear_basis([x ^ vectors[0] for x in vectors])) == n
    print("Switched inputs, tags, solutions, projected diagonal dimension", n, tag, solutions, n)
    # All assignments forbidden. Neither side can give a real solution.
    f = Program(tag, 3, [clause(j) for j in range(8)])
    assert not any(all(holds(c, f.genuine(a)) for c in f.rows)
                   for a in product(range(2), repeat=3))
    assert len(view.groups) % 2 == 1
    for active_tag in (0, 1):
        test = Pseudo(f, active_tag)
        print("Always normalized NO, tag, labels, fibers", active_tag, len(test.names), test.stats())


def ordinary():
    # Same-scope complete forbidden lists. The actual binary space here
    # can be enumerated, as can the projection onto all combinations of
    # the surviving selectors. Check all linear representatives.
    for accepted in (1, 2, 3):
        clauses = [clause(i) for i in range(accepted, 8)]
        if accepted % 2 == 1:
            clauses.append(clauses[0])
        groups, conflict = gate_space(clauses)
        s = Space(groups, conflict, 3)
        assert len(s.basis) == accepted+1 and len(groups) % 2 == 1
        assignments = []
        for v in product(*groups[:3]):
            options = [[i for i in g if all(not conflict(i,j) for j in v)] for g in groups[3:]]
            if all(options):
                assert all(len(o) == 1 for o in options)
                assignments.append(sum(1 << j for j in v+tuple(o[0] for o in options)))
        assert len(assignments) == accepted
        # There is also a zero-diagonal tensor on the three variable
        # blocks. It is one on every unordered choice of one value per
        # variable. Keep it in the list of projected competitors.
        lifted = [sum(bit for triple, bit in s.units.items() if all(a >> i & 1 for i in triple))
                  for a in assignments]
        lifted.append(sum(s(*t) for t in product(*groups[:3])))
        assert len(linear_basis(lifted)) == len(linear_basis(lifted+list(s.basis))) == accepted+1
        signals = assignments+[sum(1 << j for j in g) for g in groups[:3]]
        points = (1 << accepted)-1
        cols = [sum(((w >> i) & 1) << j for j, w in enumerate(signals)) for i in range(s.n)]
        q = qsize(s.n)
        dist = count_image(cols, q, accepted+3)
        assert len(dist) == 1 << (accepted+3)
        def project(x, z):
            return x & ((z & points) | ((7 << accepted) if z >> accepted else 0))
        def row(matrix, t):
            src, v = matrix >> accepted, t >> accepted
            h = 0
            for i in range(3):
                for j in range(3):
                    if i != j and src >> i & 1 and v >> j & 1:
                        h ^= 1 << (3-i-j)
            return (t & matrix & points) | (h << accepted)
        linear = {x:sum(dist[t] for t in dist if parity(t & x)) for x in dist}
        weights = {k:sum(dist[t]*linear[row(k,t)] for t in dist) for k in dist}
        costs = []
        for src in range(2 << accepted):
            if not parity(src & points):
                continue
            kept = []
            for x in dist:
                candidates = {project(x,z) for z in range(2 << accepted) if parity(z & points)}
                best = min(weights[m] for m in candidates)
                if 200*best <= 37*q**4:
                    assert best == 0
                    kept.append(x)
                if x == points:
                    nearest = [m for m in candidates if weights[m]*5 <= 7*best]
                    assert all(m.bit_count()==1 for m in nearest)
                    costs.append(best)
                assert min(weights[project(x,src^z)] for z in range(2 << accepted)
                           if not parity(z & points)) == best
            assert sorted(kept) == [x for x in sorted(dist) if x & points != points]
            lifts = [z for z in range(2 << accepted) if not parity(z & points)
                     and all(project(x,z) == project(x,src) for x in kept)]
            assert len(lifts) == int(accepted == 1)
        print("Tiny SAT, field rows, solution count, representatives, nearest weights",
              q*q, accepted, len(costs), costs)


if __name__ == "__main__":
    assert 7*128**2 < 30*63**2
    defaults()
    ordinary()
    subspace(0)
    subspace(1)
