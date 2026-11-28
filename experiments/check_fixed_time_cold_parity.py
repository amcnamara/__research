"""Check fixed-time propagation, conditional erasure and local Gibbs redraws."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, log
from random import Random

from check_fractional_matching_orientations import literal_masses, physical_fixture
from cold_switch_parity_walk import PhysicalParityScan, SignedRound, corner_witnesses
from soft_matching_expander_first_edge import breaks
from two_positive_rounds_on_expander_copies import pack, table_failures, unpack


def printed_controls(rng):
    local = erased = toggled = 0
    for r in (1, 3, 7):
        _, encoder, switch, clouds, initial, _ = corner_witnesses(r)
        cloud = clouds[switch]
        native = SignedRound(encoder.length, encoder.tables)
        assert all(initial[:42]) and (cloud.sites[cloud.terminal], cloud.offsets[cloud.terminal]) == (0, 1)
        assert sum(initial) == 10944*r
        for i in range(encoder.length):
            neighbors = {i ^ 1}
            if native.at[i]:
                neighbors.update(set(native.at[i][0])-{i})
            pair_cost = native.local_costs(initial, i)
            assert 1 <= len(neighbors) <= 3 and pair_cost[initial[i]] == 0
            assert pair_cost[1-initial[i]] in (1, 2)
            local += 1
        adj = [set() for _ in cloud.sites]
        for a, b, _ in cloud.edges:
            adj[a].add(b)
            adj[b].add(a)
        connected = {cloud.terminal}
        for size in range(1, 13):
            border = set.union(*(adj[i] for i in connected))-connected
            cut = sum(w for a, b, w in cloud.edges if (a in connected) != (b in connected))
            assert 1563*cut >= 2*size and cut % 2 == 0
            ref = None
            for trial in range(3):
                context = initial if not trial else bytearray(rng.choices((0, 1), k=encoder.length))
                phases, flags, padding = unpack(encoder, clouds, context)
                for i in border:
                    phases[switch][i] = 0
                for i in connected:
                    phases[switch][i] = 1
                before = pack(encoder, clouds, phases, flags, padding)
                assert cloud.component(phases[switch]) == connected
                for i in connected:
                    phases[switch][i] = 0
                after = pack(encoder, clouds, phases, flags, padding)
                support = tuple(i for i, (a, b) in enumerate(zip(before, after)) if a != b)
                assert 0 in support and len(support) <= 24*size
                assert ref is None or ref == support
                ref = support
                loss = breaks(before)+table_failures(encoder, before)-breaks(after)-table_failures(encoder, after)
                assert 2*loss == cut
                erased += 1
                toggled += len(support)
            connected.add(rng.choice(sorted(border)))
    assert 1563*(20+24*88)-88 == 3332228
    # e < 11/4 by bounding n! >= 3! 4^(n-3) for n>=3.
    assert 1+1+F(1, 2)+F(1, 6)/(1-F(1, 4)) < F(11, 4) and F(11, 4)**2 < 8
    return local, erased, toggled


def redraw(law, weights, mask):
    """Resample the specified bits using literal exterior sums."""
    mass, totals = {}, {}
    for x, (p, w) in enumerate(zip(law, weights)):
        fiber = x & ~mask
        mass[fiber] = mass.get(fiber, 0)+p
        totals[fiber] = totals.get(fiber, 0)+w
    return [mass[x & ~mask]*w/totals[x & ~mask] for x, w in enumerate(weights)]


def scan(law, weights, k):
    rows = [redraw(law, weights, 1 << i) for i in range(k)]
    return [sum(p)/k for p in zip(*rows)]


def tv(a, b):
    return sum(abs(x-y) for x, y in zip(a, b))/2


def entropy(law, target):
    return sum(float(p)*log(float(p/q)) for p, q in zip(law, target) if p)


def reduced_exact():
    # A coherent four-cycle on an explicitly nonproduct positive background.
    k, eta = 4, F(1, 7)
    space = range(1 << k)
    base = [1+((3*x+x.bit_count()) % 7) for x in space]
    weights = [b*eta**sum((x >> i ^ x >> ((i+1) % k)) & 1 for i in range(k))
               for x, b in zip(space, base)]
    target = [w/sum(weights) for w in weights]
    bound = max(F(base[x], base[x ^ (1 << i)]) for x in space for i in range(k))
    u = min(w/(w+weights[x ^ (1 << i)]) for x, w in enumerate(weights) for i in range(k))
    v = u/2
    c = (u-v)/(u*(1-v))
    assert c >= F(1, 2)
    initial = [F(x == 0) for x in space]
    actual, embedded = initial, [initial]
    errors = [F(0)]*k
    h0 = entropy(initial, target)
    spent = 0.0
    mixtures = blocks = conditionals = 0
    for t in range(23):
        atoms = [comb(t, s)*(1-v)**s*v**(t-s) for s in range(t+1)]
        assert sum(atoms) == 1
        assert [sum(a*row[x] for a, row in zip(atoms, embedded)) for x in space] == actual
        if t:
            assert max(atoms)**2*t*v*(1-v) <= 1
        mixtures += len(atoms)
        residuals = [tv(actual, redraw(actual, weights, 1 << i)) for i in range(k)]
        for size in range(1, k+1):
            for subset in combinations(range(k), size):
                mask = sum(1 << i for i in subset)
                joint = redraw(actual, weights, mask)
                swept = actual
                for i in subset:
                    swept = redraw(swept, weights, 1 << i)
                assert tv(actual, swept) <= sum(residuals[i] for i in subset)
                assert (2*u)**size*tv(actual, joint) <= tv(actual, swept)
                blocks += 1
        old = embedded[-1]
        step = scan(old, weights, k)
        new = [(p-v*q)/(1-v) for p, q in zip(step, old)]
        parts = [redraw(old, weights, 1 << i) for i in range(k)]
        assert all(p >= 0 for p in new) and sum(new) == 1
        prefix = sum(float(tv(old, part))**2 for part in parts)*float(2*c/k)
        drop = entropy(old, target)-entropy(new, target)
        assert prefix <= drop+1e-14
        spent += prefix
        assert spent <= h0+1e-14
        embedded.append(new)
        actual = scan(actual, weights, k)
        a = bound*eta**2/(1+bound*eta**2)
        errors = [(1-F(1, k))*errors[i]+(a+errors[(i-1) % k]+errors[(i+1) % k])/k for i in range(k)]
        for i in range(k):
            p = sum(actual[x] for x in space if x >> i & 1)
            assert p <= errors[i]
            for x in space:
                if not any(x >> j & 1 for j in ((i-1) % k, (i+1) % k)):
                    y = x & ~(1 << i)
                    assert weights[y | (1 << i)]/(weights[y]+weights[y | (1 << i)]) <= a
                    conditionals += 1
    return mixtures, blocks, conditionals, float(sum(actual[1::2])), spent, h0


def microscopic():
    body, clauses = physical_fixture()
    masses = literal_masses(body, clauses)
    edges = [(i, i+1) for i in range(4)]
    tables = [((0, 2, 3), (0, 7)), ((1,), (0, 1))]
    comparisons = 0
    for eta in (F(1, 2**43), F(1, 2**64)):
        walk = PhysicalParityScan(body, edges, tables, eta, copies=2)
        words = [bytearray((x >> i) & 1 for i in range(4)) for x in range(16)]
        def observed(word):
            return breaks(word)+sum(sum(word[i] << j for j, i in enumerate(sites)) not in ok
                                    for sites, ok in tables)
        weights = [eta**observed(word)*mass for word, mass in zip(words, masses)]
        for x, word in enumerate(words):
            for i in range(4):
                y = x ^ (1 << i)
                local = walk.site_stage(word, i).weights
                w, v = local[(word[i],)]*masses[x], local[(1-word[i],)]*masses[y]
                assert v/(v+w) == weights[y]/(weights[x]+weights[y])
                comparisons += 1
    return len(masses), comparisons


if __name__ == "__main__":
    print("Printed neighborhoods, conditional erasures, toggled bits:", printed_controls(Random(44863)), flush=True)
    print("Binomial atoms, joint redraws, local odds, endpoint, entropy charged and available:", reduced_exact(), flush=True)
    print("Literal physical masses and heat-bath conditionals:", microscopic(), flush=True)
