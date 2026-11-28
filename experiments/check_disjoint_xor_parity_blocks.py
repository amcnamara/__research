"""Dispersed matched observations, marked endpoint covariance and actual conditional full weights."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import Random

from affine_physical_xor_path import local_interval
from check_affine_physical_xor_path import literal_syndrome_masses, literal_weight, scattered
from check_physical_gate_graph import body_fixture
from check_xor_output_parity_path import small
from disjoint_xor_parity_blocks import DisjointParityStage, from_block_clauses, from_paired_clauses, host_bound
from known_parent_xor_gas import BITS, DispersedRing, Group
from physical_xor_parent_law import ParentStage
from xor_output_parity_path import ParityPath, parity_suffix


def table_controls():
    # Compare block masses on a two-copy miniature with explicit six-bit sums.
    body, _, _ = scattered()
    edges = ((0, 1), (1, 2), (2, 3))
    stage = DisjointParityStage(body.stage, [(edges, list(product(BITS, repeat=3)))], 2)
    rng = Random(1991)
    groups = [stage.base.groups[g] for g in stage.members[0]]
    tables = [[rng.randrange(1, 13) for _ in group.words] for group in groups]
    amounts = [[sum(w for w, work in zip(table, group.words) if work[0] == b) for b in BITS]
               for table, group in zip(tables, groups)]
    hist = {}
    for y in product(BITS, repeat=6):
        pattern = tuple(y[j] ^ y[j+1] for j in (0, 2, 4))
        hist[pattern] = hist.get(pattern, 0)+prod(pair[b] for pair, b in zip(amounts, y))
    all_patterns = list(product(BITS, repeat=3))
    masks = 0
    for mask in range(1, 256):
        allowed = tuple(pattern for j, pattern in enumerate(all_patterns) if mask >> j & 1)
        # The underlying group lists and supplied marked tables are fixed in this enumeration.
        stage.patterns = (allowed,)
        assert stage.block_mass(0, tables) == sum(hist[p] for p in allowed)
        vals = stage.block_words(0, tables, rng)
        assert stage.allowed([vals.get(j, ()) for j in range(len(stage.base.groups))])
        masks += 1
    refs = 0
    for lam, phase, signs, relations in product((F(1, 5), F(1, 2**96)), BITS,
                                                product(BITS, repeat=2), product(BITS, repeat=2)):
        p = 2*lam/(1+lam)**2 if phase else lam/(1+lam)
        copies = []
        for sign, relation in zip(signs, relations):
            copies.extend((p, 1-p) if phase and (relation ^ (sign and j == 0)) else (1-p, p) for j in range(24))
        actual = parity_suffix(copies)[0]
        for s in BITS:
            assert actual[s] == (1+(-1)**(s ^ (phase*(signs[0] ^ signs[1])))*(1-2*p)**48)/2
            refs += 1
    return masks, refs


def native_hosts():
    k = 6
    edges = [(j, j+1) for j in range(k) for _ in range(24)]
    rows, _, parents = body_fixture(k+1, edges, None, 1, 1, 5185)
    path = [(parents[j], parents[j+1]) for j in range(k)]
    results = []
    for size in (2, 3):
        if size == 2:
            constraints = [(path[j], path[j+3], j % 2) for j in range(3)]
            sampler = from_paired_clauses(rows, 2, 17, constraints)
        else:
            constraints = [(path[i::2], [(0, 0, 1), (0, 1, 0), (1, 0, 0)]) for i in BITS]
            sampler = from_block_clauses(rows, 2, 17, constraints)
        st, base = sampler.stage, sampler.stage.base
        assert all(len(block) == size for block in st.blocks)
        assert all(len(gs) == 24 for block in st.blocks for gs in block)
        assert all(len(st.scopes[i]) == 2*size for i in range(len(st.blocks)))
        cross = max_sel = max_spacer = 0
        for v in range(len(base.ports)):
            zone = st.port(v) | {v}
            selectors = sum(y < base.n for y in zone)
            max_sel = max(max_sel, selectors)
            max_spacer = max(max_spacer, len(zone)-selectors)
            if st.by_vertex[v]-sampler.body.stage.by_vertex[v]:
                cross += 1
                assert all(st.parent_zones[p] <= zone for p in st.by_vertex[v])
        assert cross > 0 and max_sel <= 960*size**2+244*size
        assert max_spacer <= 4*size*(2016*size+2)+max(2016*size, 32+1008*size+4)
        assert host_bound(size) < F(1, 8)
        results.append((size, len(base.ports), cross, max_sel, max_spacer))
    return results


def marked_source(copies):
    # Two spatially separate edges, one unobserved edge between them, and four pinned parents.
    groups, reads = [], []
    focal = []
    for e, count in enumerate((copies, copies, copies)):
        template, _ = small(count, {})
        for j in range(count):
            g = len(groups)
            groups.append(template.stage.base.groups[j])
            reads.append((e, e+1))
            if e in (0, 2) and j == 0:
                focal.append(g)
    for j in range(4):
        groups.append(Group('parent', (0,), ((),), (0,)))
        reads.append((j,))
    groups.append(Group('reward', (0,), ((0,), (1,))))
    groups.append(Group('probe', (0,), ((),)))
    reads.extend(((), ()))
    equality = []
    for _ in BITS:
        equality.append(len(groups))
        groups.append(Group('equality', (0, 0), ((),)))
        reads.append(())
    protected = [(focal[0], 0), (equality[0], 0), (focal[1], 0), (equality[1], 0)]
    other = [(g, slot) for g, group in enumerate(groups)
             for slot in range(21 if group.kind == 'copy' else 1) if (g, slot) not in protected]
    Random(79).shuffle(other)
    order = other+protected
    ring = DispersedRing(1, groups, order, 0, 2, F(2559, 2560), 0)
    return ParentStage(ring, reads, 4, {0: 0, 1: 1, 2: 0, 3: 1}), (1+len(other), 3+len(other))


def cross_marks():
    checked = 0
    for count in (2, 24):
        base, (u, v) = marked_source(count)
        for s in BITS:
            condition = [(((0, 1), (2, 3)), [(0, s), (1, 1 ^ s)])]
            st = DisjointParityStage(base, condition, count)
            assert v not in base.port(u) and v in st.port(u)
            marg1, marg2, combined = (st.activity(0, frozenset(mask)) for mask in ((u,), (v,), (u, v)))
            a = 1-2*st.probability_one(0)
            z = (-1)**s
            m = 2*count
            expected = st.theta**2*F(2, 75)**2*z*a**(m-2)*(1-a*a)**2/(4*(1+z*a**m)**2)
            assert combined-marg1*marg2 == expected and (combined > marg1*marg2) == (s == 0)
            checked += 1
    return checked


def complete_draws(rng):
    body, rows, chunks = scattered()
    sums = literal_syndrome_masses(body, rows, chunks)
    edges = ((0, 1), (1, 2), (2, 3))
    cases = [[((edges[0], edges[2]), [(0, s), (1, 1 ^ s)])] for s in BITS]
    cases.append([(edges, [(0, 0, 1), (0, 1, 0), (1, 0, 0)])])
    draws = atoms = 0
    for conditions in cases:
        st = DisjointParityStage(body.stage, conditions, 2)
        total = sum(value for word, value in enumerate(sums)
                    if all(tuple(word >> edges.index(e) & 1 for e in block) in allowed
                           for block, allowed in conditions))
        lo, hi = local_interval(st, F(1, 8))
        assert lo <= total <= hi <= F(9, 8)*lo
        sample = ParityPath(body, st).prepare_sampler()
        for _ in range(3):
            bits, colors = sample(rng)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            tau = tuple(bits[v] for v in body.selector_ids)
            parents = tuple(bits[v] for v in body.parent_ids)
            assert st.allowed(work) and parents[0] == 1 and parents[2] == 0
            actual = literal_weight(rows, st.base, bits, colors)
            assert st.atom_weight(parents, (tau, work, colors)) == actual
            assert F(actual, hi) <= F(actual, total) <= F(actual, lo)
            draws += 1
            atoms += 1
    # Release the parents and retain all touched parents and outputs from the same component.
    base = ParentStage(body.stage.base, body.stage.reads, body.stage.count)
    st = DisjointParityStage(base, cases[1], 2)
    sample = st.prepare_full_sampler()
    for _ in range(3):
        parents, result = sample(rng)
        assert st.allowed(result[1]) and len(parents) == 4
        draws += 1
    for broken in ([((edges[0], edges[0]), [(0, 1)])], [(edges, [])],
                   [((edges[0],), [(0,)]), ((edges[0],), [(1,)])]):
        try:
            DisjointParityStage(base, broken, 2)
        except ValueError:
            continue
        raise AssertionError('an invalid table collection was accepted')
    return draws, atoms


def orientation_cost():
    tested = 0
    for m in range(1, 7):
        n = 1 << m
        p = [F(j+1, n*(n+1)//2) for j in range(n)]
        for t in range(m+1):
            cost = sum(mu*mu/(mu/F(1 << (m-t))) for mu in p)
            assert cost == 1 << (m-t)
            tested += 1
    return tested


def cut_menus(rng):
    def probabilities(n):
        weights = [rng.randrange(1, 12) for _ in range(n)]
        return [F(w, sum(weights)) for w in weights]

    cube = (3, 4, 5)
    p = [F(x**3, sum(t**3 for t in cube)) for x in cube]
    joint = [F(1, 2)*F(w, 25)**2 for w in (9, 16)]+[F(1, 2)]
    assert sum(a*a/b for a, b in zip(p, joint)) == F(125, 108)**2
    tested = partitions = 0
    for n in range(2, 7):
        for r in range(1, min(n, 3)+1):
            atoms = [rng.randrange(1, 8) for _ in range(n)]
            norm = sum(a**3 for a in atoms)
            p = [F(a**3, norm) for a in atoms]
            scale = 1 << 40
            upper = None
            for assignment in product(range(r), repeat=n):
                loads = [sum(a*a for a, label in zip(atoms, assignment) if label == j) for j in range(r)]
                # A rigorous upper bound on the cost of this explicit partition.
                root = sum(a*(isqrt(a*scale**2)+1) for a in loads)
                value = F(root, scale*norm)**2
                upper = value if upper is None else min(value, upper)
                partitions += 1
            for _ in range(12):
                weights = probabilities(r)
                left, right = [probabilities(n) for _ in weights], [probabilities(n) for _ in weights]
                total = 0
                for u, mass in enumerate(p):
                    q = [w*l[u]*v[u] for w, l, v in zip(weights, left, right)]
                    split = [mass*y/sum(q) for y in q]
                    cost = mass**2/sum(q)
                    assert sum(x**2/y for x, y in zip(split, q)) == cost
                    total += cost
                assert total >= upper
                tested += 1
    return tested, partitions


if __name__ == '__main__':
    print('Allowed tables and signed 48-output references:', table_controls(), flush=True)
    print('Printed hosts (width, sites, extra parent joins, maximum selectors and spacers):', native_hosts(), flush=True)
    print('Cross-edge marked coefficients:', cross_marks(), flush=True)
    print('Full physical draws and literal microscopic atom scores:', complete_draws(Random(6927)), flush=True)
    print('Exact orientation costs after sharing a prefix:', orientation_cost(), flush=True)
    print('Cut-product menus and candidate partitions:', cut_menus(Random(4487)), flush=True)
