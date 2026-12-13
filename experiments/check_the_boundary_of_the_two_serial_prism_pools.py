"""Reconstruct charged slots from signed serial rows. Count fixed exteriors and full words."""

from reading_one_blue_branch_in_a_serial_prism import amplified
from paying_for_blue_fork_search_in_a_serial_prism import SignedPaths
import z3


def locate(rows, z):
    """Return negative z, fresh occurrence, then the two P and two Q contacts."""
    p = SignedPaths(rows)
    blue, red = p.routes
    shared = set(blue) & set(red) & p.core
    pair, = (s for s in blue.values() if len(s) == 2 and z in s)
    x, = pair-{z}
    entries = [{v: q for q in p.pools[j] for v in p.g[1-j][q] if v in shared}
               for j in (0, 1)]
    cells = []
    while True:
        x, = blue[x]
        if x not in shared:
            break
        row, = (s for s in red.values() if len(s) == 2 and x in s)
        y, = row-{x}
        assert y in shared
        bits = [x, y]
        for j in (0, 1):
            for v in (x, y):
                # A literal row with this shared site as a target of a pool head.
                u = entries[j][v]
                bits.append(u)
        cells.append(bits)
    return p, cells


def model(rows, p, cells, z, branch):
    u = {i: z3.Bool(str(i)) for i in p.names}
    s = z3.Solver()
    s.add(legal(rows, u))
    s.add(u[z] == bool(branch))
    s.add(*(u[x] == bool(j) for j, pool in enumerate(p.pools) for x in pool))
    s.add(*(u[c[0]] != bool(branch) for c in cells))
    s.add(*(u[c[1]] for c in cells))
    status = s.check()
    assert status in (z3.sat, z3.unsat)
    if status == z3.unsat:
        return None
    m = s.model()
    return {i: int(z3.is_true(m.eval(v, model_completion=True))) for i, v in u.items()}


def inside(rows, base, live):
    """Keep each unsatisfied row as one forbidden masked value."""
    loc = {x: 1 << j for j, x in enumerate(live)}
    req = []
    for row in rows:
        if any(x for x in row if abs(x) not in loc and base[abs(x)] == (x > 0)):
            continue
        a = sum(loc[x] for x in row if x > 0 and x in loc)
        b = sum(loc[-x] for x in row if x < 0 and -x in loc)
        req.append((a | b, b))
    return sum(all(w & t != b for t, b in req) for w in range(1 << len(live)))


def predecessors(edges, v):
    return {u for u, targets in edges.items() if v in targets}


def boundary(p, cells, rows, n, m):
    blue, red = p.routes
    y = cells[0][1]
    pos, = predecessors(blue, y)
    fork, = predecessors(blue, pos)
    end, = red[cells[-1][0]]
    # All blue positions strictly before the first new variable and all red
    # positions after the last new clause, except for the fresh occurrences.
    old = set()
    for stack, neighbors in (([fork], lambda v: predecessors(blue, v)),
                             (list(red[end]), lambda v: red[v])):
        seen = set()
        while stack:
            v = stack.pop()
            if v not in seen and v in p.core:
                stack.extend(neighbors(v))
                seen.add(v)
        old.update(seen)
    old.discard(fork)
    old.difference_update(v for cell in cells for v in cell[:2])
    b = n+1+m
    h = 14*m+4*b
    assert len(old) == h
    pools = {v: j for j, seq in enumerate(p.pools) for v in seq}
    erased = set()
    for row in rows:
        ids = set(map(abs, row))
        if ids & old:
            erased.update(ids & pools.keys())
    for j, seq in enumerate(p.pools):
        interval = tuple(v for c in cells for v in c[2+2*j:4+2*j])
        lo = seq.index(interval[0])
        hi = lo+len(interval)
        assert lo == len(cells)+(4*m, b)[j]+2 and seq[lo:hi] == interval
        erased.update((seq[lo-1], seq[hi]))
    assert erased.isdisjoint(v for c in cells for v in c)
    assert len(erased) <= 6*h+4
    return old, {i: pools[i] for i in erased}


def legal(rows, u):
    return z3.And(*(z3.Or(*(u[x] if x > 0 else z3.Not(u[-x]) for x in r)) for r in rows),
                  z3.Or(*u.values()), z3.Not(z3.And(*u.values())))


def hostile(rows, p, z, cells, old, clear, base):
    """Challenge every retained easy pattern at once, with the constants excluded."""
    easy = {v: z3.Bool(f'e{v}') for v in p.names}
    s = z3.Solver()
    s.add(legal(rows, easy))
    assert s.check(easy[z]) == z3.sat
    forced = [(x, 0) for c in cells for x in (c[0], c[2])]
    forced.extend((x, 1) for c in cells for x in (c[1], c[5]))
    assert s.check(easy[z], z3.Or(*(easy[v] != bool(b) for v, b in forced))) == z3.unsat
    if base is None:
        assert s.check(z3.Not(easy[z])) == z3.unsat
        return
    s.add(easy[z])
    restored = dict(easy)
    restored.update({v: z3.BoolVal(bool(base[v])) for v in old})
    restored.update({v: z3.BoolVal(bool(b)) for v, b in clear.items()})
    prev_x, prev_b, prev_d = True, False, True
    for cell in cells:
        x, y, a, b, c, d = vals = [z3.Bool(f'h{v}') for v in cell]
        restored.update(zip(cell, vals))
        s.add(z3.Or(x, y), z3.Implies(x, prev_x), z3.Implies(a, x), z3.Implies(b, y),
              z3.Implies(x, c), z3.Implies(y, d), z3.Not(z3.And(a, b)), z3.Or(c, d),
              z3.Not(z3.And(prev_b, a)), z3.Or(prev_d, c))
        prev_x, prev_b, prev_d = x, b, d
    assert s.check() == z3.sat
    assert s.check(z3.Or(restored[z], z3.Not(legal(rows, restored)))) == z3.unsat
    v = cells[-1][5]
    w = p.pools[1][p.pools[1].index(v)+1]
    restored[w] = easy[w]
    assert s.check(z3.Not(easy[w]), z3.Not(restored[v]), z3.Not(legal(rows, restored))) == z3.sat
    assert any(set(row) == {-cells[-1][4], v, w} for row in rows)
    print("lost clause without boundary reset", (-cells[-1][4], v, w))


def census(rows, p, z):
    from check_a_late_prism_fork_from_raw_signed_clauses import profiles
    c = profiles(rows, p.core)
    how = tuple(sum(w for lab, w in c.items() if (z in lab) == b) for b in (0, 1))
    print("signed cores, H and E, two tap bins", len(c), how, (how[0]+2, how[1]+1), flush=True)
    return how


def tap_slots(n, rows, z, words):
    """Use the ordered guarded rows and lifted selections. No successor change."""
    from types import SimpleNamespace
    from check_exact_prism_sampling_across_late_sat_branches import actual_program, data
    from check_numbered_branch_taps_on_the_switched_prism import labelled
    from reading_one_blue_branch_in_a_serial_prism import branch_slot
    from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard
    for inverted in (False, True):
        rec = data(SimpleNamespace(program=actual_program(n, rows, inverted)))
        guard = SignedGuard(rec, allow_rail_first=True)
        assert guard.clauses == tuple(tuple(sorted(r, key=abs)) for r in rows)
        slots = [branch_slot(guard, z, b) for b in (False, True)]
        assert slots[0] != slots[1]
        for w in [None, (0,)*n, (1,)*n]+words:
            sel = labelled(rec, guard, w)
            bit = 0 if w is None else w[z-1]
            assert [(j in sel) for j in slots] == [bit, 1-bit]
            assert ((rec.marker in sel) ^ inverted) == (w is not None)
        print("inverted, slots, full selections", inverted, slots, len(words)+3)


def transfer(k):
    # curr[a] counts all-one first occurrences, last P second switch a.
    curr = (1, 0)
    q = suffix = 0
    for _ in range(k):
        v, w = curr
        suffix = 4*suffix + 4*(v+w)-2*q
        q = 2*v+w
        curr = 6*v+3*w, v+w
        assert 2*sum(curr) >= 13*(v+w)
    return sum(curr), sum(curr)+suffix


def shorter(n, m, p):
    if min(n, m, p) < 1:
        raise ValueError("positive lengths required")
    B = 7*(14*m+4*(n+1+m))+4
    k = (10*(B+p+1)+6)//7
    assert 7*k >= 10*(B+p+1)
    return k


def run():
    yes = [(1, -1, -1)]
    no = [(1, 1, 1), (-1, -1, -1)]
    assert 13**10 > 128*8**10
    assert [transfer(k) for k in (1, 2, 3)] == [(7, 11), (46, 86), (301, 619)]
    for f, k, totals in [(yes, 1, (58611506688, 225853834464)),
                         (yes, 2, (27442518729120, 36129663823104)),
                         (yes, 3, None), (no, 1, (0, 4509781263187200))]:
        g, z = amplified(1, f, k)
        rows = g.clauses
        p, cells = locate(rows, z)
        assert len(cells) == k
        old, clear = boundary(p, cells, rows, 1, len(f))
        hidden = model(rows, p, cells, z, 0)
        easy = model(rows, p, cells, z, 1)
        assert easy is not None and (hidden is None) == (f == no)
        hostile(rows, p, z, cells, old, clear, hidden)
        words = []
        for base in (hidden, easy):
            if base is None:
                continue
            weights = tuple(inside(rows, base, [x for c in cells for x in c[start:]])
                            for start in (1, 0))
            assert weights == (transfer(k) if base is hidden else (4**k, 4**k))
            words.append(tuple(base[i] for i in range(1, g.N+1)))
            print("k, z-bit, old, cleared, interior counts", k, base[z], len(old), len(clear), weights)
        if totals is not None:
            assert census(rows, p, z) == totals
        if k == 1:
            tap_slots(g.N, rows, z, words)
    for f in (yes, no):
        k = shorter(1, len(f), 8)
        g, z = amplified(1, f, k)
        p, cells = locate(g.clauses, z)
        old, clear = boundary(p, cells, g.clauses, 1, len(f))
        assert len(cells) == k
        assert transfer(k)[0] >= 2**(7*len(old)+4+8+1)*4**k
        print("scale k, sites, erased", k, g.N, len(old)+len(clear))


if __name__ == "__main__":
    run()
