"""Exact controls for generating a private-edge permutation from one scalar Boolean draw."""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, lcm, prod
from random import Random

from interior_selector_marginal import IDENTITY, bridge, mul, private, trace_chain
from permuted_cycle_body_edges import even_block, form, symmetrizer
from physical_cycle_wall_locations import controls, edge_slots
from sampler_local_views import mgg_edges


BITS = (0, 1)


def trace(matrix):
    return sum(matrix[i][i] for i in range(3))


def suffix_sums(letters, length):
    """Sum ordered transfer products with exactly j remaining false controls."""
    tables = [[IDENTITY]]
    for size in range(1, length + 1):
        row = []
        for j in range(size + 1):
            terms = [mul(letters[c], tables[-1][j - (1-c)]) for c in BITS
                     if 0 <= j - (1-c) < size]
            row.append([[sum(t[i][h] for t in terms) for h in range(3)] for i in range(3)])
        tables.append(row)
    return tables


def branches(prefix, letters, tables, size, false_left):
    result = []
    for truth in BITS:
        j = false_left - (1-truth)
        if 0 <= j < size:
            new_prefix = mul(prefix, letters[truth])
            weight = trace(mul(new_prefix, tables[size-1][j]))
            result.append((truth, j, new_prefix, weight))
    return result


def draw_order(controls, letters, tables, rng):
    """Return a labeled order, given a complete Boolean word's private control values."""
    labels = [[i for i, truth in enumerate(controls) if truth == c] for c in BITS]
    for pool in labels:
        rng.shuffle(pool)
    prefix, j = IDENTITY, len(labels[0])
    output = []
    for size in range(len(controls), 0, -1):
        choices = branches(prefix, letters, tables, size, j)
        draw = rng.randrange(sum(choice[-1] for choice in choices))
        for truth, remaining, after, weight in choices:
            if draw < weight:
                output.append(labels[truth].pop())
                j, prefix = remaining, after
                break
            draw -= weight
    return tuple(output)


def test_suffix_conditionals():
    tested = 0
    for spacer in (1, 2, 4):
        letters = [mul(private(c), bridge(spacer)) for c in BITS]
        tables = suffix_sums(letters, 8)
        for m in range(1, 9):
            for word in product(BITS, repeat=m):
                prefix, j = IDENTITY, word.count(0)
                mass = F(1)
                normalizer = trace(tables[m][j])
                for offset, c in enumerate(word):
                    choices = branches(prefix, letters, tables, m-offset, j)
                    total = sum(choice[-1] for choice in choices)
                    assert total == trace(mul(prefix, tables[m-offset][j]))
                    _, j, prefix, weight = next(choice for choice in choices if choice[0] == c)
                    mass *= F(weight, total)
                assert mass == F(trace_chain([letters[c] for c in word]), normalizer)
                tested += 1
    return tested


def test_labeled_joint():
    letters = [mul(private(c), bridge(2)) for c in BITS]
    orders = list(permutations(range(5)))
    controls = [(x, y, x ^ z, 1 - y, int(not x or z)) for x, y, z in product(BITS, repeat=3)]
    tables = suffix_sums(letters, 5)
    raw = [[trace_chain([letters[word[i]] for i in order]) for order in orders]
           for word in controls]
    joint_z = sum(map(sum, raw))
    iso = [F(7, 9)**word.count(0) for word in controls]
    iso = [p/sum(iso) for p in iso]
    rng = Random(731)
    generated = [F(0)] * len(orders)
    tilted = [F(0)] * len(orders)
    bounds = []
    for word, row, probability in zip(controls, raw, iso):
        j = word.count(0)
        norm = factorial(j)*factorial(5-j)*trace(tables[5][j])
        assert norm == sum(row)
        bound = probability/F(norm, joint_z)
        bounds.append(bound)
        assert sorted(draw_order(word, letters, tables, rng)) == list(range(5))
        for i, wt in enumerate(row):
            gen, av = probability*F(wt, norm), F(wt, joint_z)
            assert gen/av == bound
            generated[i] += gen
            tilted[i] += av
    assert sum(generated) == sum(tilted) == 1
    assert min(tilted) < max(tilted)
    assert all(p <= max(bounds)*a for p, a in zip(generated, tilted))
    return len(orders)*len(controls)


def test_isolated_chart():
    r = F(1, 9)
    t = 2*r/(1+r*r)
    gate_constant = (1+r)*(1+r*r)
    gate_sum = {}
    for left, right, slot, t0, t1 in product(BITS, repeat=5):
        local = sum(r**edge_slots(left, right, slot, (t0, t1), aux).count(0)
                    for aux in product(BITS, repeat=2))
        active = (t0, t1)[slot ^ int(left < right)] if left != right else 0
        assert local == gate_constant*t**active
        gate_sum[left, right, slot, t0, t1] = local

    n, sites, coupling = 3, 9, 6
    edges = mgg_edges(3)
    slots = (1, 0, 1)
    records = 0
    closed_z = open_z = active_closed = F(0)
    for tau in product(BITS, repeat=sites):
        minority = tau.count(0)
        cut = sum(tau[i] != tau[j] for i, j in edges)
        if 0 < minority <= sites//2:
            assert cut >= minority
        for x in product(BITS, repeat=n):
            pin = sum(x[i]*(1-tau[i]) for i in range(n))
            reward = 2**(sites-minority)*(1+r)**minority
            baseline = gate_constant**n * 2**sites * t**sum(a != b for a, b in zip(x, x[1:]))
            expected = r**(coupling*cut + pin) * reward
            opened = expected * gate_constant**n
            closed = expected
            for i in range(n):
                a, b = x[i], x[(i+1)%n]
                local = gate_sum[a, b, slots[i], *tau[n+2*i:n+2*i+2]]
                closed *= local
                if i+1 < n:
                    opened *= local/gate_constant
            assert t*opened <= closed <= opened
            if minority <= sites//2:
                assert opened/baseline <= r**(5*minority)
                active_closed += closed
            closed_z += closed
            open_z += opened
            records += 1
    assert active_closed > closed_z/2
    assert t*open_z <= closed_z <= open_z
    return records


def test_regeneration():
    r = F(1, 11)
    t = 2*r/(1+r*r)
    refresh = 2*t/(1+t)
    widths = (2, 2, 3)
    tested = 0
    for x in product(BITS, repeat=1+sum(widths)):
        offset = 0
        blocks = []
        for width in widths:
            section = x[offset:offset+width+1]
            direct = prod((refresh/2 if a != b else 1-refresh/2)
                          for a, b in zip(section, section[1:]))
            bad = (1-refresh)**width
            all_copy = int(len(set(section)) == 1)
            good_law = (direct-bad*all_copy)/(1-bad)
            blocks.append((good_law, bad/(1-bad)*all_copy))
            offset += width
        base = prod(1-(1-refresh)**w for w in widths)/2
        joint = sum(base*prod(row[m] for row, m in zip(blocks, masks))
                    for masks in product(BITS, repeat=len(widths)))
        switches = sum(a != b for a, b in zip(x, x[1:]))
        assert joint == F(1, 2)*t**switches/(1+t)**(len(x)-1)
        tested += 1
    return tested


def test_printed_orders():
    """Run scalar selection, a conditional Boolean draw and the labeled sampler on a small cycle."""
    n, sites = 3, 9
    slots = (1, 0, 1)
    edges = mgg_edges(3)
    letters = [mul(private(c), bridge(2)) for c in BITS]
    raw = list(map(even_block, letters))
    metric = symmetrizer(raw)
    # Positive rational test vectors give genuine scalar Rayleigh activities.
    candidates = []
    for vec in ((1, 1), (1, 2), (1, 3)):
        dual = tuple(sum(metric[i][j]*vec[j] for j in range(2)) for i in range(2))
        denom = sum(a*b for a, b in zip(dual, vec))
        false, true = [F(form(mat, dual, vec), denom) for mat in raw]
        if 0 < false < true:
            candidates.append((false, true))
    assert candidates
    m = len(controls((0,)*n, slots, (0,)*sites, (0,)*(2*n), (0,)*sites, edges)[0])
    tables = suffix_sums(letters, m)
    best, choice = F(0), None
    # Clear denominators so every small-chart state has an integer weight.
    for false, true in candidates:
        r = false/true
        a, b = r.numerator, r.denominator
        t = 2*r/(1+r*r)
        u, v = t.numerator, t.denominator
        states = []
        for tau in product(BITS, repeat=sites):
            inactive = tau.count(0)
            if inactive > sites//2:
                continue
            cut = sum(tau[i] != tau[j] for i, j in edges)
            reward = (2*b)**(sites-inactive)*(a+b)**inactive
            for x in product(BITS, repeat=n):
                violated = cut+sum(x[i]*(1-tau[i]) for i in range(n))
                walls = sum(tau[n+2*i+(slots[i] ^ int(x[i] < x[i+1]))]
                            for i in range(n-1) if x[i] != x[i+1])
                wt = reward*a**violated*b**(len(edges)+n-violated)*u**walls*v**(n-1-walls)
                states.append(((x, tau), wt))
        weight_sum = sum(w for _, w in states)
        scale = b**(sites+len(edges)+n)*v**(n-1)
        score = true**m*((1+r)*(1+r*r))**n*F(weight_sum, scale)
        if score > best:
            best, choice = score, (r, states, weight_sum)
    rng = Random(283)
    r, states, total = choice
    count = 0
    for _ in range(5):
        position = rng.randrange(total)
        for (x, tau), wt in states:
            if position < wt:
                break
            position -= wt
        rewards = []
        for bit in tau:
            # Choice one has relative penalty r precisely at an inactive selector.
            w = F(1) if bit else r
            rewards.append(int(rng.randrange(w.denominator+w.numerator) < w.numerator))
        gates = []
        for i in range(n):
            gate_words = list(product(BITS, repeat=2))
            weights = [r**edge_slots(x[i], x[(i+1)%n], slots[i],
                                     tau[n+2*i:n+2*i+2], z).count(0) for z in gate_words]
            probs = [weight/sum(weights) for weight in weights]
            den = lcm(*(p.denominator for p in probs))
            draw = rng.randrange(den)
            for z, prob in zip(gate_words, probs):
                w = prob.numerator*(den//prob.denominator)
                if draw < w:
                    gates.extend(z)
                    break
                draw -= w
        body = controls(x, slots, tau, gates, rewards, edges)[0]
        order = draw_order(body, letters, tables, rng)
        assert len(body) == m and sorted(order) == list(range(m))
        assert trace_chain([letters[body[i]] for i in order]
                           + [mul(private(tau[0], probe=True), bridge(2, 1))]) > 0
        count += 1
    return count, m


if __name__ == "__main__":
    words = test_suffix_conditionals()
    joint = test_labeled_joint()
    chart = test_isolated_chart()
    regen = test_regeneration()
    generated, labels = test_printed_orders()
    print(f"Verified {words:,} literal fixed-count paths and {joint:,} labeled joint atoms.")
    print(f"Checked {chart:,} open/closed selector-source words and {regen:,} regenerated path words.")
    print(f"Generated {generated} full legal orders on the {labels}-edge labeled cycle control.")
