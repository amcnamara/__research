"""Exact regeneration and physical endpoint controls on a folded inhomogeneous cycle."""

from fractions import Fraction as F
from itertools import product
from math import prod

from interior_selector_marginal import W, bridge, private


LABELS = tuple(range(4))
BITS = (0, 1)


def unary(i, a):
    return 23+(i+2*a)%5


def edge(i, a, b):
    return 29+(i+2*a+b)%4+(1+i%3)*(a == b)


def source_word(labels):
    return tuple(v//2 for v in labels)+tuple(v%2 for v in reversed(labels))


def source_mass(word):
    n = len(word)
    return prod(unary(i, a)*edge(i, a, word[(i+1)%n]) for i, a in enumerate(word))


def folded_potentials(k):
    """Slice j contains source sites j and 2k-1-j, including both cycle closure edges."""
    n = 2*k
    first = [unary(0, a//2)*unary(n-1, a%2)*edge(n-1, a%2, a//2) for a in LABELS]
    steps = []
    for j in range(k-1):
        other = n-2-j
        def entry(a, b):
            return (edge(j, a//2, b//2)*edge(other, b%2, a%2)
                    *unary(j+1, b//2)*unary(other, b%2))
        steps.append([[entry(a, b) for b in LABELS] for a in LABELS])
    last = [edge(k-1, a//2, a%2) for a in LABELS]
    return first, steps, last


def kernels(first, steps, last):
    h = last
    rev = []
    for phi in reversed(steps):
        weights = [[phi[a][b]*h[b] for b in LABELS] for a in LABELS]
        h = [sum(row) for row in weights]
        rev.append([[F(v, h[a]) for v in row] for a, row in enumerate(weights)])
    z = sum(f*w for f, w in zip(first, h))
    initial = [F(f*w, z) for f, w in zip(first, h)]
    return initial, list(reversed(rev)), z


def good_flags(length, eps):
    """Choose the first refresh, then independently draw the later flags."""
    good = 1-(1-eps)**length
    flags = {}
    for first in range(length):
        head_prob = (1-eps)**first*eps/good
        for tail in product(BITS, repeat=length-1-first):
            word = (0,)*first+(1,)+tail
            flags[word] = head_prob*prod(eps if b else 1-eps for b in tail)
    assert sum(flags.values()) == 1
    for word, prob in flags.items():
        assert prob*good == prod(eps if b else 1-eps for b in word)
    return flags


def block_tables(steps, eps, widths):
    U = F(1, len(LABELS))
    residual = [[[(v-eps*U)/(1-eps) for v in row] for row in mat] for mat in steps]
    assert all(min(row) >= 0 and sum(row) == 1 for mat in residual for row in mat)
    tables = []
    offset = 0
    for width in widths:
        flags = good_flags(width, eps)
        rows = {}
        end_law = [[F(0) for b in LABELS] for a in LABELS]
        for word in product(LABELS, repeat=width+1):
            rates = [residual[offset+i][a][b] for i, (a, b) in enumerate(zip(word, word[1:]))]
            all_bad = prod(rates)
            good = sum(prob*prod(U if refresh else rate for refresh, rate in zip(pattern, rates))
                       for pattern, prob in flags.items())
            rows[word] = (good, all_bad)
            end_law[word[0]][word[-1]] += good
        assert all(row == end_law[0] for row in end_law)
        for a in LABELS:
            for b in BITS:
                assert sum(r[b] for w, r in rows.items() if w[0] == a) == 1
        # Good blocks may retain information in their prefix before the first refresh.
        if width > 1:
            assert any(rows[(0, *w)][0] != rows[(1, *w)][0]
                       for w in product(LABELS, repeat=width))
        tables.append(rows)
        offset += width
    assert offset == len(steps)
    return tables


def physical_check(hist_source, hist_regen):
    """A selector changes one private-pair control; an open bridge tests two ternary endpoints."""
    assert hist_source == hist_regen
    q = F(2, 7)
    spacer, demand = 2, 1
    kappa = F(3, W**spacer-1)
    actual_bridge = bridge(spacer, demand)
    reference = sum(map(sum, private(1)))
    cases = 0
    for marked, opened in product(BITS, repeat=2):
        direct = F(0)
        marked_mass = F(0)
        for (a, b), prob in hist_source.items():
            left = private(int(not marked or not a))
            right = private(b)
            # Sum all four physical endpoint labels directly, with the bridge term expanded.
            direct += prob*q**marked*sum(
                left[i][j]*right[r][s]*
                (F(actual_bridge[j][r], W**spacer-1)-1 if opened else 1)
                for i, j, r, s in product(range(3), repeat=4))/reference**2
        for (a, b), prob in hist_regen.items():
            left = private(int(not marked or not a))
            right = private(b)
            z1, z2 = sum(map(sum, left)), sum(map(sum, right))
            end1 = [F(sum(row[j] for row in left), z1) for j in range(3)]
            end2 = [F(sum(right[r]), z2) for r in range(3)]
            hit = sum(end1[j]*end2[r] for j, r in product(range(3), repeat=2)
                      if (j-r-demand)%3 == 0)
            marked_mass += prob*q**marked*F(z1*z2, reference**2)*(kappa*hit if opened else 1)
        assert direct == marked_mass > 0
        cases += 1
    return cases


def main():
    widths = (2, 1, 2)
    k = 1+sum(widths)
    first, phi, last = folded_potentials(k)
    initial, steps, partition = kernels(first, phi, last)
    eps = F(3, 5)
    assert len(set(initial)) > 1
    assert all(v >= eps/len(LABELS) for matrix in steps for row in matrix for v in row)
    bad_probs = [(1-eps)**b for b in widths]
    good_reference = prod(1-p for p in bad_probs)
    masks = tuple(product(BITS, repeat=len(widths)))
    mask_odds = {m: prod(p/(1-p) for bit, p in zip(m, bad_probs) if bit) for m in masks}
    assert good_reference*sum(mask_odds.values()) == 1
    block = block_tables(steps, eps, widths)
    totals = dict.fromkeys(masks, 0)
    hist = {mask: dict.fromkeys(product(BITS, repeat=2), 0) for mask in masks}
    direct_hist = dict.fromkeys(product(BITS, repeat=2), 0)
    raw_total = 0
    for labels in product(LABELS, repeat=k):
        word = source_word(labels)
        raw = source_mass(word)
        raw_total += raw
        folded = first[labels[0]]*last[labels[-1]]*prod(
            mat[a][b] for mat, a, b in zip(phi, labels, labels[1:]))
        assert raw == folded
        target = F(raw, partition)
        label_prob = initial[labels[0]]*prod(mat[a][b] for mat, a, b in zip(steps, labels, labels[1:]))
        assert label_prob == target
        start = 0
        parts = []
        for length, table in zip(widths, block):
            parts.append(table[labels[start:start+length+1]])
            start += length
        features = (labels[widths[0]]//2, labels[-1]//2)
        direct_hist[features] += target
        summed = 0
        for mask in masks:
            # The starting label is an independent seed in every mask, including all bad.
            conditional = initial[labels[0]]*prod(row[bad] for row, bad in zip(parts, mask))
            totals[mask] += conditional
            hist[mask][features] += conditional
            summed += mask_odds[mask]*conditional
        assert good_reference*summed == target
    assert raw_total == partition and all(t == 1 for t in totals.values())
    all_bad = (1,)*len(widths)
    # A later good block separates the first block endpoint from the final one.
    # Consecutive bad blocks can transmit dependence across the two endpoint queries.
    for mask in masks:
        p = hist[mask]
        determinant = p[0, 0]*p[1, 1]-p[0, 1]*p[1, 0]
        if 0 in mask[1:]:
            assert determinant == 0
        else:
            assert determinant != 0
    rebuilt = {k: good_reference*sum(mask_odds[m]*hist[m][k] for m in masks) for k in direct_hist}
    cases = physical_check(direct_hist, rebuilt)
    # Repeat the local modification test separately on the all-bad chart.
    # This chart can be computed with only residual kernels from its true start.
    U = F(1, len(LABELS))
    residual = [[[(v-eps*U)/(1-eps) for v in row] for row in mat] for mat in steps]
    chart = {(a, None): p for a, p in enumerate(initial)}
    for j, mat in enumerate(residual, 1):
        next_chart = {}
        for (a, record), mass in chart.items():
            for b in LABELS:
                key = (b, b//2 if j == widths[0] else record)
                next_chart[key] = next_chart.get(key, 0)+mass*mat[a][b]
        chart = next_chart
    bad_hist = {key: sum(mass for (b, rec), mass in chart.items() if (rec, b//2) == key)
                for key in direct_hist}
    cases += physical_check(bad_hist, hist[all_bad])
    print(f"Folded {2*k}-spin cycle: {4**k} exact normalized words, {len(masks)} block masks, "
          f"widths {widths}, refresh probability {eps}, all-bad mass {prod(bad_probs)}.")
    print(f"Eight endpoint dependence comparisons and {cases} selector/bridge mass comparisons passed.")


if __name__ == "__main__":
    main()
