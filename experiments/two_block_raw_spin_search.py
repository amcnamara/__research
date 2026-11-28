"""Exact controls for two-block raw-word search and the systematic conditional heat bath."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from clamped_raw_word_gap import gate_sum
from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from sampler_local_views import mgg_edges


BITS = (0, 1)


def physical_pair():
    # Two raw variables in opposite blocks. The single ordered test is (a OR !b OR a).
    # Illustrative short compiler constants: one body repetition, one coupling, one spacer.
    n = 4
    edges = mgg_edges(2)
    private_edges = [mul(private(c), bridge(1)) for c in BITS]
    probe_edges = [mul(private(c, probe=True), bridge(1, 1)) for c in BITS]
    assert W == 3*A+1
    weights, envelopes = {}, {}
    pair_z = [sum(map(sum, private(c))) for c in BITS]
    probe_z = sum(map(sum, private(1, probe=True)))
    for a, b in product(BITS, repeat=2):
        mass, envelope = 0, 0
        for tau in product(BITS, repeat=n):
            equalities = [val for i, j in edges for val in (not tau[i] or tau[j], not tau[j] or tau[i])]
            pin = [tau[0] or not a, tau[1] or not b]
            for gate in BITS:
                actual = tau[2], 1-a, gate
                gate_tests = [actual != (u, v, 1-u*v) for u, v in product(BITS, repeat=2)]
                gate_tests.append(not gate or not b or a)
                for reward in product(BITS, repeat=n):
                    controls = pin+gate_tests+[s or not y for s, y in zip(tau, reward)]+equalities
                    factors = [private_edges[int(s)] for s in controls]+[probe_edges[tau[0]]]
                    mass += trace_chain(factors)
                    envelope += prod(pair_z[int(c)] for c in controls)*probe_z*(W+2)**len(factors)
        weights[a, b] = mass
        envelopes[a, b] = envelope
        assert 0 < mass <= envelope
    for b in BITS:
        proposal_z = sum(envelopes[a, b] for a in BITS)
        accepted = [F(envelopes[a, b], proposal_z)*F(weights[a, b], envelopes[a, b]) for a in BITS]
        z = sum(weights[a, b] for a in BITS)
        assert [v/sum(accepted) for v in accepted] == [F(weights[a, b], z) for a in BITS]
    total = sum(weights.values())
    return {key: F(v, total) for key, v in weights.items()}


def two_block_checks(pi):
    # One sweep draws A given B, then B' given A. The projected B kernel is reversible.
    pa = [sum(pi[a, b] for b in BITS) for a in BITS]
    pb = [sum(pi[a, b] for a in BITS) for b in BITS]
    draw_a = [[pi[a, b]/pb[b] for a in BITS] for b in BITS]
    draw_b = [[pi[a, b]/pa[a] for b in BITS] for a in BITS]
    kernel = [[sum(draw_a[b][a]*draw_b[a][v] for a in BITS) for v in BITS] for b in BITS]
    assert all(pb[b]*kernel[b][v] == pb[v]*kernel[v][b] for b, v in product(BITS, repeat=2))
    det = pi[0, 0]*pi[1, 1]-pi[0, 1]*pi[1, 0]
    theta = det**2/(pa[0]*pa[1]*pb[0]*pb[1])
    assert 0 < theta < 1 and kernel[0][0]+kernel[1][1]-1 == theta
    for start in BITS:
        qb = [F(b == start) for b in BITS]
        init_cost = 1/pb[start]-1
        for s in range(1, 5):
            qa = [sum(qb[b]*draw_a[b][a] for b in BITS) for a in BITS]
            q = {(a, b): qa[a]*draw_b[a][b] for a, b in pi}
            next_b = [sum(q[a, b] for a in BITS) for b in BITS]
            assert next_b == [sum(qb[b]*kernel[b][v] for b in BITS) for v in BITS]
            assert sum(q[k]**2/pi[k] for k in q)-1 == init_cost*theta**(2*s-1)
            assert sum(x*x/y for x, y in zip(next_b, pb))-1 == init_cost*theta**(2*s)
            # Relative importance cost of the full pair equals the cost of its newly drawn A.
            assert sum(pi[k]**2/q[k] for k in q) == sum(y*y/x for x, y in zip(qa, pa))
            qb = next_b
    return theta


def loss(word, rows):
    return sum(not any(word[abs(lit)-1] == int(lit > 0) for lit in row) for row in rows)


def clone(rows):
    """Replace literal occurrences by private sites and tie each nontrivial fiber on a cycle."""
    fibers = {}
    work = []
    vertex = 0
    for row in rows:
        fresh = []
        for lit in row:
            vertex += 1
            fibers.setdefault(abs(lit), []).append(vertex)
            fresh.append(vertex if lit > 0 else -vertex)
        work.append(tuple(fresh))
    consistency = []
    for sites in fibers.values():
        if len(sites) < 2:
            continue
        for i, j in zip(sites, sites[1:]+sites[:1]):
            consistency.append((-i, j))
    return work, consistency, fibers


def primal(rows, n):
    graph = {v: set() for v in range(1, n+1)}
    for row in rows:
        scope = set(map(abs, row))
        for v in scope:
            graph[v].update(scope-{v})
    return graph


def descend(graph):
    color = {v: 0 for v in graph}
    assert max(map(len, graph.values())) <= 5
    flips = 0
    while True:
        for v, neighbors in graph.items():
            same = sum(color[v] == color[u] for u in neighbors)
            if same >= 3:
                assert same > len(neighbors)-same
                color[v] ^= 1
                flips += 1
                break
        else:
            break
    assert flips <= sum(map(len, graph.values()))//2
    assert all(sum(color[v] == color[w] for w in ns) <= 2 for v, ns in graph.items())
    return color, flips


def doubled_control(compiled, n, color):
    def shift(row):
        return tuple(lit+n if lit > 0 else lit-n for lit in row)
    doubled = compiled+[shift(row) for row in compiled]
    g = primal(doubled, 2*n)
    colors = {**color, **{i+n: 1-c for i, c in color.items()}}
    assert Counter(colors.values()) == {0: n, 1: n}
    assert all(sum(colors[v] == colors[w] for w in ns) <= 2 for v, ns in g.items())
    return doubled


def clone_controls():
    # All 64 signings and all 64 clone assignments, including distinct literals
    # at different positions that refer to the same old variable.
    scopes = ((1, 1, 2), (1, 2, 2))
    count = 0
    round_cost = 0
    for signs in product((-1, 1), repeat=6):
        rows = [tuple(s*v for s, v in zip(signs[3*i:3*i+3], row)) for i, row in enumerate(scopes)]
        work, ties, fibers = clone(rows)
        compiled = work+ties
        d = max(map(len, fibers.values()))
        graph = primal(compiled, 6)
        color, flips = descend(graph)
        assert flips and max(map(len, graph.values())) == 4
        doubled_control(compiled, 6, color)
        best_old = 2
        for old in product(BITS, repeat=2):
            lifted = [None]*6
            for v, sites in fibers.items():
                for j in sites:
                    lifted[j-1] = old[v-1]
            old_loss = loss(old, rows)
            assert loss(lifted, compiled) == old_loss
            best_old = min(best_old, old_loss)
        best_new = len(compiled)
        for word in product(BITS, repeat=6):
            rounded = tuple(int(2*sum(word[j-1] for j in fibers[v]) > len(fibers[v])) for v in (1,2))
            work_loss, tie_loss = loss(word, work), loss(word, ties)
            orig = loss(rounded, rows)
            assert orig <= work_loss+(d//2)*tie_loss
            best_new = min(best_new, work_loss+tie_loss)
            round_cost += orig > work_loss
            count += 1
        assert best_new == best_old  # Fibers have size three in this fixture.
    assert round_cost
    # Every pair of the two copies, including representatives with different colors and costs.
    rows = [(1, 1, 1), (-1, -1, -1)]
    work, ties, _ = clone(rows)
    compiled = work+ties
    color, _ = descend(primal(compiled, 6))
    doubled = doubled_control(compiled, 6, color)
    words = list(product(BITS, repeat=6))
    costs = [loss(w, compiled) for w in words]
    assert min(costs) == 1
    for i, a in enumerate(words):
        for j, b in enumerate(words):
            actual = loss(a+b, doubled)
            assert actual == costs[i]+costs[j] and 2*min(costs[i], costs[j]) <= actual
    return count, round_cost


def private_ports(rows, central):
    compiled, owners = [], []
    for row in rows:
        fresh = []
        for lit in row:
            owners.append(abs(lit)-1)
            port = central+len(owners)
            compiled.extend([(-abs(lit), port), (abs(lit), -port)])
            fresh.append(port if lit > 0 else -port)
        compiled.append(tuple(fresh))
    return compiled, owners


def port_control():
    checks = 0
    for signs in product((-1, 1), repeat=6):
        rows = [tuple(s*v for s, v in zip(signs[j:j+3], (1, 2, 3))) for j in (0, 3)]
        centers = list(product(BITS, repeat=3))
        ports = list(product(BITS, repeat=6))
        # Switch variables so that zero is a high-loss word. Compare each original
        # assignment to the corresponding switched one before applying the compiler.
        gauge = max(centers, key=lambda x: loss(x, rows))
        original = rows
        rows = [tuple(-lit if gauge[abs(lit)-1] else lit for lit in row) for row in original]
        old_zero = loss((0, 0, 0), rows)
        assert 8*old_zero >= len(rows) and old_zero > 0
        compiled, owners = private_ports(rows, 3)
        d = max(Counter(owners).values())
        for a in centers:
            old_loss = loss(a, rows)
            assert old_loss == loss(tuple(x^s for x, s in zip(a, gauge)), original)
            copy = tuple(a[i] for i in owners)
            assert loss(a+copy, compiled) == old_loss
            for y in ports:
                new_loss = loss(a+y, compiled)
                assert new_loss >= max(old_loss, old_zero-d*sum(a), old_zero-sum(y))
                checks += 1
        assert min(loss((0, 0, 0)+y, compiled) for y in ports) == old_zero
        assert min(loss(a+(0,)*6, compiled) for a in centers) == old_zero
    return checks


def phase_projection():
    # Keep both homogeneous selector sectors of the actual three-port work example.
    # All private gate bits and all rewards are integrated at lambda=1/16.
    rows, _ = private_ports([(1, 2, 3)], 3)
    labels = list(product(BITS, repeat=3))
    lam, ns = F(1, 16), 16
    assert 6+len(rows) <= ns
    phase = [{}, {}]
    for a, y in product(labels, repeat=2):
        word = a+y
        for b in BITS:
            mass = (2 if b else 1+lam)**ns * (1 if b else lam**sum(word))
            for row in rows:
                trip = tuple(int(word[abs(lit)-1] == (lit > 0)) for lit in row)
                mass *= gate_sum(b, trip+(trip[-1],)*(3-len(trip)), lam)
            phase[b][a, y] = mass
    norms = [sum(t.values()) for t in phase]
    ratios = []
    for balance_phases in BITS:
        raw = {k: sum(table[k]/z if balance_phases else table[k]
                      for table, z in zip(phase, norms)) for k in phase[0]}
        norm = sum(raw.values())
        pi = {k: v/norm for k, v in raw.items()}
        pa = {a: sum(pi[a, y] for y in labels) for a in labels}
        py = {y: sum(pi[a, y] for a in labels) for y in labels}
        kernel = {(y, z): sum(pi[a, y]*pi[a, z]/(py[y]*pa[a]) for a in labels)
                  for y, z in product(labels, repeat=2)}
        assert all(py[y]*kernel[y, z] == py[z]*kernel[z, y] for y, z in kernel)
        zero = (0, 0, 0)
        mu = py[zero]
        projected = sum(pa[a]*(pi[a, zero]/pa[a]-mu)**2 for a in labels)
        rayleigh = py[zero]*(kernel[zero, zero]-mu)/(mu*(1-mu))
        assert rayleigh == projected/(mu*(1-mu))
        cov = pi[zero, zero]-pa[zero]*mu
        corr2 = cov**2/(pa[zero]*(1-pa[zero])*mu*(1-mu))
        assert 0 < corr2 <= rayleigh < 1
        ratios.append(rayleigh)
    return ratios


def main():
    count, changed = clone_controls()
    print(f"{count} signed clone-round losses, {changed} assignments cost a work-row failure "
          "on rounding; 4096 doubled-copy losses.")
    pi = physical_pair()
    theta = two_block_checks(pi)
    print(f"Exact physical pair on 2 raw sites and 4 selectors: squared maximal correlation "
          f"{float(theta):.12g}; both starting labels and four sweep counts passed.")
    checks = port_control()
    ratios = phase_projection()
    print(f"{checks} central/port raw loss comparisons, including both zero-pinned barriers. "
          f"Zero-port Rayleigh quotients {float(ratios[0]):.9f} (native chart masses), "
          f"{float(ratios[1]):.9f} (equal phase mixture).")


if __name__ == "__main__":
    main()
