"""Unfiltered information on both observed partial sums of a cubic label.

Cut masses, likelihood thresholds, minimizers and layer counts are integers.
Only the entropy diagnostics use floating point. Records are functions of the
full input sample and hidden filter bit, before selection.
"""

from collections import Counter, defaultdict
from math import fsum, log2
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear


def log_floor(a, b):
    """Floor log2(a/b) at positive integers, including exact ties."""
    n = a.bit_length()-b.bit_length()
    return n - ((a << max(-n, 0)) < (b << max(n, 0)))


def entropy(counts):
    n = sum(counts)
    return fsum(x * log2(n/x) for x in counts if x) / n


def record_price(frequencies):
    """One unfiltered record. Return masses, floored costs and diagnostics."""
    total = sum(frequencies.values())
    left, right = Counter(), Counter()
    for (u, v), f in frequencies.items():
        left[u] += f
        right[v] += f
    a = {u: log_floor(total, f) for u, f in left.items()}
    b = {v: log_floor(total, f) for v, f in right.items()}
    price, inat, lower = {}, [], 0
    for (u, v), f in frequencies.items():
        d = left[u]*right[v]
        w = max(0, log_floor(f*total, 3*d))
        assert f*total < (6*d << w)
        inat.append(f*log2(f*total/d))
        lower += f*w
        price[u, v] = w
    info = fsum(inat)
    assert info + 1e-8 >= lower
    return total, left, right, a, b, price, info, lower


def moment(a, b, m):
    return min(m, a, b, max(a, b)//2)


def product_test(row, graph, offset, m):
    total, left, right, a, b, _, _, _ = row
    hist = Counter()
    # Loop also over product cells of zero joint mass.
    for x, f in left.items():
        for y, g in right.items():
            if x ^ y ^ offset in graph:
                hist[moment(a[x], b[y], m)] += f*g
    tail = 0
    for t in range(m, 0, -1):
        tail += hist[t]
        assert (tail << t) <= 4*total**2
    assert sum(n << t for t, n in hist.items()) <= (1+2*m)*total**2
    return len(left)*len(right)


def point(scores):
    """Minimize over all cut pairs including coincident and virtual cuts."""
    m = len(scores)-1
    two_gamma, i, j, level = min(
        (3*max(a, b) + j-i, i, j, max(a, b))
        for i, (a, _, _) in enumerate(scores)
        for j, (_, b, _) in enumerate(scores) if i <= j)
    assert two_gamma <= m and 3*level <= m
    loss = max([0]+[moment(a, b, m)-w for a, b, w in scores[1:-1]])
    n = max(0, two_gamma//6-loss)
    wsum = sum(w for a, b, w in scores[1:-1])
    for s in range(1, n+1):
        r = s+loss
        last = next(l for l in range(1, m+1) if scores[l][1] < r)
        first = max(l for l in range(last) if scores[l][0] < r)
        assert last-first >= two_gamma - 3*r
        assert all(w >= s for _, _, w in scores[first+1:last])
        assert 6*n <= sum(w >= s for _, _, w in scores[1:-1]) + 3*s + 1
    assert max(0, 3*n-1)**2 <= 2*wsum
    assert max(0, two_gamma-6*loss-8)**2 <= 8*wsum
    return i, j, level, loss, wsum, n, two_gamma


def audit(graph, h, offset, outcomes, record):
    """(tape, multiplicity, retained) entries. Preserve hidden rejection."""
    m = len(h)
    tables = [defaultdict(Counter) for _ in range(m+1)]
    labels, saved = Counter(), []
    for z, mass, ok in outcomes:
        y = linear(h, z) ^ offset
        u = 0
        path = []
        for j in range(m+1):
            t = record(j, u, y ^ offset ^ u, z, ok) if 0 < j < m else 0
            v = y ^ offset ^ u
            tables[j][t][u, v] += mass
            if ok:
                path.append((t, u, v))
            if j < m and z >> j & 1:
                u ^= h[j]
        if ok:
            assert y in graph
            labels[y] += mass
            saved.append((y, mass, path))

    tot = sum(sum(row.values()) for row in tables[0].values())
    yes = sum(labels.values())
    assert yes and tot >= yes
    info = floor_price = pairs = 0
    for table in tables:
        for name, counts in table.items():
            row = table[name] = record_price(counts)
            info += row[-2]
            floor_price += row[-1]
            pairs += product_test(row, graph, offset, m)

    groups = defaultdict(Counter)
    avg_loss = mgf = paid = steps = gamma = 0
    for y, mass, path in saved:
        scores = []
        for table, (t, u, v) in zip(tables, path):
            _, _, _, a, b, prices, *_ = table[t]
            scores.append((a[u], b[v], prices[u, v]))
        i, j, level, loss, wsum, n, g = point(scores)
        groups[i, j, level, path[i][0], path[j][0]][y] += mass
        mgf += mass << loss
        avg_loss += mass*loss
        paid += mass*wsum
        steps += mass*n
        gamma += mass*g
    for (i, j, level, _, _), labels_here in groups.items():
        assert len(labels_here)**2 <= 1 << (3*level+6+j-i)
    assert paid <= floor_price
    assert mgf <= yes+6*tot*(m-1)*(1+2*m)
    assert max(0, gamma-6*avg_loss-8*yes)**2 <= 8*yes*paid
    cond = fsum(sum(c.values())*entropy(c.values()) for c in groups.values())/yes
    assert cond <= gamma/(2*yes)+3+1e-10
    assert max(0, cond-7-3*log2(mgf/yes))**2 <= 2*paid/yes+1e-8
    return (tot, labels, info/tot, paid/tot, cond, pairs, steps/yes, gamma/(2*yes))


def constant(*_):
    return 0


def shared(b, denominator):
    return [(y, 1, True) for y in sorted(cubic(b))] + (
        [(1, (denominator-1) << b, False)] if denominator > 1 else [])


def controls():
    for b in (4, 6, 8):
        q, graph = 1 << b, cubic(b)
        h = [1 << i for i in range(2*b)]
        reference = None
        for kind, outcomes in [
            ("product", ((y, 1, y in graph) for y in range(q*q))),
            ("rare", shared(b, b)),
            ("matched", shared(b, q)),
            ("always", shared(b, 1)),
        ]:
            tot, labels, info, cost, cond, pairs, steps, gamma = audit(
                graph, h, 0, outcomes, constant)
            if reference is None:
                reference = labels
            assert labels == reference and entropy(labels.values()) == b
            if kind == "product":
                assert info == cost == 0
            else:
                assert info > 0
            print(b, kind, "1/p", tot//q, "I", round(info, 8),
                  "floor", round(cost, 5), "E Gamma", round(gamma, 5),
                  "checked", pairs, "layers", round(steps, 5))
        # The whole prefix as the cut record removes conditional dependence.
        row = audit(graph, h, 0, shared(b, 1), lambda j, u, *rest: u)
        assert row[2] == row[4] == row[7] == 0


def random_checks():
    rng = Random(1539)
    cases = pairs = extra = 0
    for _ in range(48):
        m = rng.randrange(4, 10)
        b = 3
        graph = cubic(b)
        h = [rng.randrange(64) for _ in range(m)]
        offset = rng.choice(sorted(graph))
        outcomes = [(z, rng.randrange(1, 51), False) for z in range(1 << m)]
        for z in range(1 << m):
            if (offset ^ linear(h, z)) in graph and (not z or rng.randrange(3)):
                outcomes.append((z, rng.randrange(1, 51), True))
        for f in [constant, lambda j, u, v, z, ok: ((z >> j) ^ u ^ (v >> 1) ^ ok) & 3]:
            row = audit(graph, h, offset, outcomes, f)
            cases += 1
            pairs += row[5]
            extra += len(row[1])
    print("with hidden rejection", cases, "records and laws,", pairs,
          "product cells,", extra, "labels")


def adversarial_layers():
    # Finite thresholds above the logarithmic losses without enumerating
    # large tables. At odd b cubing is a permutation.
    for b in (31, 63, 127, 511, 1023):
        # Prefixes up to b bits and suffixes up to b bits have exact
        # uniform marginals. Larger sides recover their entire label.
        scores = []
        for j in range(2*b+1):
            a, v = min(j, b), min(2*b-j, b)
            scores.append((a, v, max(0, log_floor(1 << (a+v-b), 3))))
        i, j, level, loss, price, n, gamma = point(scores)
        assert price == (b-2)**2 and gamma == 2*b
        print("odd field", b, "I", b*b, "loss", loss,
              "price", price, "layers", n, "certified", max(3*n-1, 0)**2/2)
    # Exact integer lower certificate from the theorem with p=1/b,
    # trivial records and H=b. No large table or entropy estimate.
    b = 1024
    m = 2*b
    codes = (m+1)*(m+2)//2*(1+m//3)
    mean = 1+6*b*(m-1)*(1+2*m)
    charge = (codes-1).bit_length()+7+3*(mean-1).bit_length()
    assert 3*(b-charge)**2 > 2*b*b
    print("rare symbolic", b, "charge ≤", charge, "lower", (b-charge)**2/(2*b))


if __name__ == "__main__":
    controls()
    random_checks()
    adversarial_layers()
