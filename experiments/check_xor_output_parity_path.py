"""Parity recursions, exact physical marks and every named bit of an observed path."""

from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from check_physical_gate_graph import body_fixture, holds
from check_physical_xor_parent_law import native_term
from interior_selector_marginal import A, W, bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, COLORS, DispersedRing, Group, ROWS
from physical_xor_parent_law import DecodedGateBody, ParentStage
from xor_output_parity_path import ParityPath, ParityStage, from_parity_clauses, parity_suffix


def reference_checks():
    checked = 0
    for lam in (F(1, 16), F(2, 25), F(1, 2**96)):
        for b, relation, target, signs in product(BITS, repeat=4):
            p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
            pairs = []
            for i in range(24):
                q = 1-p if b and (relation ^ (i == 0 and signs)) else p
                pairs.append((1-q, q))
            mass = parity_suffix(pairs)[0][target]
            odd = target ^ (signs if b else 0)
            expected = sum(comb(24, j)*p**j*(1-p)**(24-j) for j in range(odd, 25, 2))
            assert mass == expected == (1+(-1)**odd*(1-2*p)**24)/2
            checked += 1
    # Enumerate every event of a three-copy toy to check the weight-symmetry criterion.
    eta = F(1, 2**48)
    for mask in range(256):
        sizes = [0]*4
        for j, word in enumerate(product(BITS, repeat=3)):
            if mask >> j & 1:
                sizes[sum(word)] += 1
        gain = sum(v*(eta**j-eta**(3-j)) for j, v in enumerate(sizes))
        assert (gain == 0) == (sizes == sizes[::-1])
    return checked


def small(copies, pins, sign=0):
    # All copies use one common selector; their private labels are physically disjoint.
    groups, reads, work, native = [], [], [], []

    def add(group, scope, names, rows):
        groups.append(group)
        reads.append(scope)
        work.append(names)
        native.append(rows)
        return len(groups)-1

    for i in range(copies):
        out = 4+5*i
        gs = tuple(range(out+1, out+5))
        table = tuple((a ^ b) ^ (sign and i == 0) for a, b in ROWS)
        rows = [(3, -out)]
        for gate, (a, b), val in zip(gs, ROWS, table):
            for tv, mismatch in ROWS:
                forbidden = (tv, val ^ mismatch, 1-(tv & mismatch))
                rows.append(tuple(-v if bit else v for v, bit in zip((3, out, gate), forbidden)))
            rows.append((-gate, -1 if a else 1, -2 if b else 2))
        add(Group("copy", (0,)*5, tuple(product(BITS, repeat=5)), (0, 0), table),
            (0, 1), (out, *gs), rows)
    for i in BITS:
        add(Group("parent", (0,), ((),), (0,)), (i,), (), [(3, -(1+i))])
    reward = 4+5*copies
    add(Group("reward", (0,), ((0,), (1,))), (), (reward,), [(3, -reward)])
    add(Group("probe", (0,), ((),)), (), (), [(3,)])
    true = [add(Group("equality", (0, 0), ((),)), (), (), [(-3, 3)]) for _ in BITS]
    marked = [(0, 0), (true[0], 0), (1, 0), (true[1], 0)]
    order = [(g, s) for g, rows in enumerate(native) for s in range(len(rows)) if (g, s) not in marked]
    Random(511).shuffle(order)
    order.extend(marked)
    ring = DispersedRing(1, groups, order, 0, 2, F(2559, 2560), 0)
    stage = ParentStage(ring, reads, 2, pins)
    return DecodedGateBody((1, 2), (3,), tuple(work), stage), [native[g][s] for g, s in order]


def literal_mark(stage, rows, phase, opened):
    body = stage.source
    fixed = {3: phase, **{v+1: bit for v, bit in body.pins.items()}}
    names = sorted({abs(v) for r in rows for v in r}-fixed.keys())
    total = 0
    for word in product(BITS, repeat=len(names)):
        bits = fixed | dict(zip(names, word))
        if (bits[4] ^ bits[9]) != stage.targets[0]:
            continue
        tables = [native_term(holds(r, bits), len(r) == 1, int(j == 0), stage.base.spacer,
                              "open" if j in opened else "closed") for j, r in enumerate(rows)]
        total += trace_chain(tables)
    return total


def short_marks():
    count = 0
    for s in BITS:
        body, rows = small(2, {0: 1}, sign=1)
        st = ParityStage(body.stage, {(0, 1): s}, copies=2)
        for b in BITS:
            for marked in ((), (0,), (len(rows)-4, len(rows)-2)):
                coeff = st.activity(b, frozenset(1+j for j in marked))
                assert coeff*st.reference(b)*(W**(st.base.spacer+1)-1)**len(rows) == literal_mark(st, rows, b, set(marked))
                count += 1
    return count


def covariances_and_draws():
    checks = draws = 0
    for m in (2, 24):
        body, rows = small(m, {0: 1, 1: 0})
        for s in BITS:
            st = ParityStage(body.stage, {(0, 1): s}, copies=m)
            u, v = 1+len(rows)-4, 1+len(rows)-2
            assert v not in body.stage.port(u) and v in st.port(u)
            single = st.activity(0, frozenset({u}))
            other = st.activity(0, frozenset({v}))
            joint = st.activity(0, frozenset({u, v}))
            p = st.probability_one(0)
            a, z = 1-2*p, (-1)**s
            cov = z*a**(m-2)*(1-a*a)**2/(4*(1+z*a**m)**2)
            assert joint-single*other == st.theta**2*F(2, 75)**2*cov
            assert (joint > single*other) == (s == 0)
            checks += 1
            # Release the parents for an actual all-odd or all-even complete draw.
            free, _ = small(m, {})
            sampled = ParityPath(free, ParityStage(free.stage, {(0, 1): s}, copies=m)).prepare_sampler()
            rng = Random(831+m+s)
            for _ in range(3):
                bits, colors = sampled(rng)
                assert sum(bits[4+5*i] for i in range(m)) % 2 == s
                assert {abs(v) for r in rows for v in r} == set(bits)
                assert len(colors) == len(rows)*(st.base.spacer+1) and set(colors) <= set(COLORS)
                draws += 1
    return checks, draws


def printed_host():
    heads = 0
    for edges, pins in (([(0, 1)]*24, False), ([(0, 1), (1, 2)]*24, True)):
        n = 1+max(v for e in edges for v in e)
        rows, outputs, parents = body_fixture(n, edges, None, 1, 1, 1170+n)
        mask = {(parents[u], parents[v]): (u+1) % 2 for u, v in edges}
        observed = from_parity_clauses(rows, 2, 17, mask, {parents[0]: 1} if pins else {})
        st, ring = observed.stage, observed.stage.base
        assert len(st.edge_groups) == n-1
        for i, gs in enumerate(st.edge_groups):
            assert len(gs) == 24
            assert all(observed.body.work_ids[g][0] in outputs for g in gs)
            assert sum(v < ring.n for v in st.zones[i]) <= 120
            assert len(st.zones[i])-sum(v < ring.n for v in st.zones[i]) <= 1008
        for i in st.free:
            zone = st.parent_zones[i]
            sels = sum(v < ring.n for v in zone)
            assert sels <= 241 and len(zone)-sels <= 2018
        for v in range(len(ring.ports)):
            zone = st.port(v) | {v}
            sels = sum(u < ring.n for u in zone)
            assert sels <= 1204 and len(zone)-sels <= 10088
        heads += len(ring.ports)
    return heads


def absolute_scores():
    body, rows = small(2, {0: 1, 1: 0}, sign=1)
    ring = body.stage.base
    by = [0, 0]
    fixed = {1: 1, 2: 0}
    names = sorted({abs(v) for r in rows for v in r}-fixed.keys())
    table = {(c, p, d): mul(private(c, p), bridge(ring.spacer, d)) for c, p, d in product(BITS, repeat=3)}
    for word in product(BITS, repeat=len(names)):
        bits = fixed | dict(zip(names, word))
        mats = [table[holds(r, bits), len(r) == 1, int(j == 0)] for j, r in enumerate(rows)]
        by[bits[4] ^ bits[9]] += trace_chain(mats) // 3**len(rows)
    rng = Random(71237)
    atom_count = 0
    for s in BITS:
        stage = ParityStage(body.stage, {(0, 1): s}, copies=2)
        assert stage.count_interval(F(1, 4)) == (by[s],)*2
        for _ in range(6):
            tau = (rng.randrange(2),)
            work = tuple(rng.choice(g.words) for g in ring.groups)
            colors = tuple(rng.randrange(3) for _ in range((ring.spacer+1)*len(rows)))
            completion = tau, work, colors
            bits, _ = body.named_draw((1, 0), completion)
            weight = 1
            for j, row in enumerate(rows):
                start = j*(ring.spacer+1)
                left, right = colors[start:start+2]
                c = holds(row, bits)
                weight *= private(c, len(row) == 1)[left][right]
                for q in range(ring.spacer):
                    following = colors[(start+q+2) % len(colors)]
                    shift = int(j == 0 and q == ring.demand_step)
                    weight *= A+int((right-following-shift) % 3 == 0)
                    right = following
            if bits[4] ^ bits[9] != s:
                weight = 0
            assert stage.atom_weight((1, 0), completion) == weight
            atom_count += 1
    return 1 << len(names), atom_count


if __name__ == "__main__":
    print(f"{reference_checks()} exact parity references and 256 event weight profiles", flush=True)
    print(f"{printed_host()} original printed host neighborhoods", flush=True)
    print(f"{short_marks()} signed literal marked coefficients", flush=True)
    checks, draws = covariances_and_draws()
    print(f"{checks} two-pin physical mark covariances and {draws} full conditioned draws")
    total, atoms = absolute_scores()
    print(f"{total} literal atom masses for the two exact syndrome counts, {atoms} complete-configuration scores")
