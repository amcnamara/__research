"""Exact controls for two-block raw-word search and the systematic conditional heat bath."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod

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
    weights, envelopes, passive_weights = {}, {}, {}
    pair_z = [sum(map(sum, private(c))) for c in BITS]
    probe_z = sum(map(sum, private(1, probe=True)))
    for a, b in product(BITS, repeat=2):
        mass, envelope, passive_mass = 0, 0, 0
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
                    weight = trace_chain(factors)
                    mass += weight
                    if 2*sum(tau) <= n:
                        passive_mass += weight
                    envelope += prod(pair_z[int(c)] for c in controls)*probe_z*(W+2)**len(factors)
        weights[a, b] = mass
        passive_weights[a, b] = passive_mass
        envelopes[a, b] = envelope
        assert 0 < mass <= envelope
    for b in BITS:
        proposal_z = sum(envelopes[a, b] for a in BITS)
        accepted = [F(envelopes[a, b], proposal_z)*F(weights[a, b], envelopes[a, b]) for a in BITS]
        z = sum(weights[a, b] for a in BITS)
        assert [v/sum(accepted) for v in accepted] == [F(weights[a, b], z) for a in BITS]
    total = sum(weights.values())
    passive = sum(passive_weights.values())
    labels = [(0,), (1,)]
    pi_pairs = {((a,), (b,)): F(v, total) for (a, b), v in weights.items()}
    mu_pairs = {((a,), (b,)): F(v, passive) for (a, b), v in passive_weights.items()}
    check_conditional_affinities(pi_pairs, mu_pairs, F(passive, total), labels, 0)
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
        passive = {k: v/norms[0] for k, v in phase[0].items()}
        weight = F(1, 2) if balance_phases else norms[0]/sum(norms)
        check_conditional_affinities(pi, passive, weight, labels)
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


def check_conditional_affinities(pi, mu, weight, labels, low_weight=1):
    """Certify the conditional overlaps in both orientations of a native joint table."""
    grid = 1 << 80
    for swap in BITS:
        projected_floor = 0
        posterior = 0
        for a in labels:
            keys = [(y, a) if swap else (a, y) for y in labels]
            p, m = sum(pi[k] for k in keys), sum(mu[k] for k in keys)
            passive_prob = weight*m/p
            assert all(pi[k]/p >= passive_prob*mu[k]/m for k in keys)
            products = [pi[k]*mu[k]/(p*m) for k in keys]
            # A certified lower bound for the conditional square-root affinity.
            lower = sum(F(isqrt(v.numerator*grid**2//v.denominator), grid) for v in products)
            assert lower**2 >= passive_prob
            projected_floor += m*lower**2
            posterior += m*(1-passive_prob)
            if sum(a) <= low_weight:
                high = sum(pi[k] for k, y in zip(keys, labels) if sum(y) > low_weight)/p
                assert 0 < 4*high*(1-high) <= 4*high
        assert 1-projected_floor <= posterior


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def dense_reflections():
    """Two bits per half, three low labels per half. All reflection entries are rational."""
    labels = range(4)
    words = list(product(labels, repeat=2))
    low = set(labels)-{3}
    inside = [i for i, (a, b) in enumerate(words) if a in low and b in low]
    outside = set(range(16))-set(inside)
    # The two macro rows have rational norms by (z²-1)²+4z²=(z²+1)².
    c, d = 99, 9999
    macro = ((F(c*c-1, 2*c), F(1)), (F(1), F(d*d-1, 2*d)))
    amp_l = (F(1, 3), F(2, 3), F(2, 3), 1)
    amp_r = (F(2, 3), F(1, 3), F(2, 3), 1)
    g = [amp_l[a]*amp_r[b]*macro[int(a==3)][int(b==3)] for a, b in words]
    f = [v*F(1, 10000)**(int(a==3)+int(b==3)) for v, (a, b) in zip(g, words)]
    zg, zf = dot(g, g), dot(f, f)
    weight = F(999, 1000)*zf/zg
    pi = [v*v/zg for v in g]
    mu = [v*v/zf for v in f]
    assert all(p > weight*m for p, m in zip(pi, mu))
    overlap2 = dot(f, g)**2/(zg*zf)
    p_low, m_high = sum(pi[i] for i in inside), sum(mu[i] for i in outside)
    assert overlap2 <= 2*(p_low+m_high) < F(1, 1000)
    orth = [u-dot(f, g)/zg*v for u, v in zip(f, g)]
    assert dot(orth, g) == 0 and dot(orth, orth) == zf*(1-overlap2)
    operators, errors, orth_errors = [], [], []
    xi = F(0)
    for side in BITS:
        full = [[[F(0)]*16 for _ in words] for kind in BITS]
        distance, mean_active = F(0), F(0)
        for a in labels:
            block = [i for i, ab in enumerate(words) if ab[side] == a]
            subg, subf = ([u[i] for i in block] for u in (g, f))
            square = dot(subg, subg)
            norm = F(isqrt(square.numerator), isqrt(square.denominator))
            assert norm**2 == square
            v = [value/norm for value in subg]
            high = v[3]**2
            if a in low:
                xi = max(xi, high)
            h = [x+int(j == 0) for j, x in enumerate(v)]
            normh2 = dot(h, h)
            assert normh2 == 2+2*v[0]
            for j in labels:
                # Prefix law for the self-inverse preparation adds mass only at zero.
                assert h[j]**2 == v[j]**2+int(j == 0)*(1+2*v[0])
            for kind, (row, denom) in enumerate(((v, 1), (h, normh2))):
                mat = [[2*x*y/denom-int(i == j) for j, y in enumerate(row)] for i, x in enumerate(row)]
                assert all(dot(mat[i], mat[j]) == int(i == j) for i in labels for j in labels)
                if kind:
                    assert [r[0] for r in mat] == v and [dot(r, v) for r in mat] == [1, 0, 0, 0]
                for i, ii in enumerate(block):
                    for j, jj in enumerate(block):
                        full[kind][ii][jj] = mat[i][j]
                if a in low:
                    # The high-by-low block has just one row, so its norm² is its Euclidean norm².
                    offdiag = sum(mat[3][j]**2 for j in low)
                    hprob = high/denom
                    assert offdiag == 4*hprob*(1-hprob) <= 4*high
            m = dot(subf, subf)/zf
            cond_aff2 = dot(subf, v)**2/dot(subf, subf)
            p_passive = weight*m/(square/zg)
            assert cond_aff2 >= p_passive
            distance += m*(1-cond_aff2)
            mean_active += m*(1-p_passive)
        refl = full[0]
        assert [dot(r, g) for r in refl] == g
        for u, expected, where in ((f, distance, errors), (orth, distance/(1-overlap2), orth_errors)):
            actual = sum(((old-dot(row, u))/2)**2 for old, row in zip(u, refl))/dot(u, u)
            assert actual == expected
            where.append(actual)
        assert distance <= mean_active
        operators.extend(full)
    assert sum(orth_errors) == sum(errors)/(1-overlap2) < F(1, 1000)
    # The normalized overlap matrix has only two macro-label directions.
    # Its nontrivial singular value is the binary correlation of the low/high labels.
    a2, d2 = macro[0][0]**2, macro[1][1]**2
    s2 = (a2*d2-1)/((a2+1)*(d2+1))
    plow = (a2+1)/(a2+2+d2)
    eig = [v*(int(a in low)+int(b in low)-2*plow) for v, (a, b) in zip(g, words)]
    assert dot(eig, g) == 0 and dot(eig, eig) > 0
    energy_action = [(2*v-dot(l, eig)-dot(r, eig))/2
                     for v, l, r in zip(eig, operators[0], operators[2])]
    assert energy_action == [(1-s2)*v for v in eig]
    assert 0 < 1-s2 <= sum(orth_errors)
    state = [int(i == 0) for i in range(16)]
    for step in range(1, 9):
        state = [v*(-1)**((i*step+i//3)%2) for i, v in enumerate(state)]
        state = [dot(row, state) for row in operators[(step-1)%4]]
        assert dot(state, state) == 1
        exit_prob = sum(state[i]**2 for i in outside)
        assert 0 < exit_prob <= 4*step**2*xi < 1
    return xi, overlap2, sum(orth_errors)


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
    xi, overlap2, energy = dense_reflections()
    print(f"Four exact 16-dimensional controlled reflections, nine low words, eight phased steps. "
          f"Maximum conditional high mass {float(xi):.9g}, squared passive overlap {float(overlap2):.9g}, "
          f"orthogonalized passive energy {float(energy):.9g}.")


if __name__ == "__main__":
    main()
