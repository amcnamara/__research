"""Exact signed marginals, anonymous old words and a gauge ambiguity in the full addresses."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from recover_signed_stars_from_pauli_fibers import edge_counts, native_minimum, recover, star_signature
from rounding_named_pauli_clause_measurements import lines, multiply, ordinary_loss


def signed(v, negative):
    return -v if negative else v


def cell_chain(hostile):
    """Each of 16 pairs tests one four-pivot setting at its four exterior corners."""
    groups = {}
    ext = 0
    p = 0
    outgoing = None
    for cell, obstruct in enumerate(hostile):
        pairs = []
        for j in range(30):
            if j == 16 and outgoing is not None:
                pairs.append(outgoing)
            else:
                pairs.append((ext+1, ext+2))
                ext += 2
        outgoing = pairs[17]
        for i in (0, 1, 2, 3, 0):
            p += 1
            rows = []
            for j, (x, y) in enumerate(pairs):
                if j < 16:
                    side = (j >> i) & 1
                    corner = 3 if not obstruct and j == 5 and i == 2 else i
                else:
                    side = int(j >= 23)
                    corner = 0
                rows.append((side, signed(x, corner & 1), signed(y, corner >> 1)))
            groups[p] = rows
    return groups


def add_markers(groups):
    out = dict(groups)
    names = {abs(v) for rows in groups.values() for _, a, b in rows for v in (a, b)}
    next_name = max(names)+1
    for i, x in enumerate(sorted(names), max(out)+1):
        sites = [x, *range(next_name, next_name+59)]
        next_name += 59
        out[i] = [(int(j >= 15), a, signed(b, j < 15))
                  for j, (a, b) in enumerate(zip(sites[::2], sites[1::2]))]
    return out


def axes_and_phases(r, all_directions):
    triples = list(lines(2))
    if all_directions:
        assert r == 1
        triples = [(a, b, q) for a, b, q, _ in triples]
        axes = {i: (i,) for i in range(1, 16)}
    else:
        random = Random(34567+r)
        # Each of the three directions is active on every one of the r two-qubit factors.
        local = [random.choice(triples)[:3] for _ in range(r)]
        axes = {i+1: tuple(row[i] for row in local) for i in range(3)}
        triples = [(1, 2, 3)]
    choices = defaultdict(dict)
    for triple in triples:
        for i, q in enumerate(triple):
            for step in (1, 2):
                a, b = triple[(i+step) % 3], triple[(i-step) % 3]
                k = sum(multiply(x, y, 2)//2 for x, y in zip(axes[a], axes[b])) % 2
                choices[q][a] = (b, k)
    return axes, choices


def sweep(groups, r, all_directions=False):
    """Equalize each local pair marginal. A second shifted sweep glues neighboring pivots."""
    axes, choices = axes_and_phases(r, all_directions)
    rows = []
    exteriors = {}
    raw_digits = {}
    next_name = 0
    for old in groups.values():
        for q, records in choices.items():
            address = list(product(records, range(2)))
            for b, t, shift in product(range(2), range(len(address)), range(2 if all_directions else 1)):
                next_name += 1
                pivot = next_name
                for index, (side, x, y) in enumerate(old):
                    a, j = address[(t+index+shift*int(index == 0)) % len(address)]
                    dest, phase = records[a]
                    h = 1 ^ side ^ (x < 0) ^ (y < 0)
                    pair = []
                    for v, d, bit in ((x, a, j), (y, dest, j ^ h ^ phase ^ b)):
                        key = (abs(v), d, bit)
                        if key not in exteriors:
                            next_name += 1
                            exteriors[key] = next_name
                            raw_digits[next_name] = axes[d]
                        pair.append(signed(exteriors[key], v < 0))
                    rows.append((signed(pivot, side), *pair))
    return rows, exteriors, raw_digits


def check_mapping(source, hidden, name_at, core):
    old_class = {}
    for (old, _, _), fine in name_at.items():
        v = hidden[fine]
        if abs(v) not in source.signed_class:
            continue
        value = signed(source.signed_class[abs(v)], v < 0)
        assert old_class.setdefault(old, value) == value
    assert len({abs(v) for v in old_class.values()}) == len(old_class)
    expected = Counter(star_signature([(signed(1, s), x, y) for s, x, y in rows], old_class)
                       for rows in core.values())
    multiplicity, remainder = divmod(sum(source.weights.values()), len(core))
    assert not remainder and source.weights == Counter({s: k*multiplicity for s, k in expected.items()})
    return multiplicity


def exact_joint_and_ambiguous_signs():
    axes, choices = axes_and_phases(1, True)
    names = {(x, a, j): i+1 for i, (x, a, j) in enumerate(product(range(4), axes, range(2)))}
    fixed, changed = Counter(), Counter()
    signed_edges = Counter()
    weighted = Counter()
    weight_old = Counter()
    for literal_signs in product(range(2), repeat=4):
        alpha, beta, gamma, eta = literal_signs
        mass = 1+alpha+2*int(alpha == beta)+3*int(gamma != eta)
        for u, v in ((0, 1), (2, 3)):
            weight_old[u, v] += mass * signed(1, literal_signs[u] ^ literal_signs[v])
        for q, records in choices.items():
            options = list(product(records, range(2)))
            for b, first, second in product(range(2), options, options):
                key, other = [], []
                for i, (a, j) in enumerate((first, second)):
                    u, v = 2*i, 2*i+1
                    dest, phase = records[a]
                    h = 1 ^ i ^ literal_signs[u] ^ literal_signs[v]
                    k = j ^ b ^ h ^ phase
                    pair = (names[u, a, j], names[v, dest, k])
                    sign = signed(1, literal_signs[u] ^ literal_signs[v])
                    signed_edges[pair] += sign
                    weighted[pair] += mass*sign
                    row = tuple(signed(w, literal_signs[t]) for t, w in zip((u, v), pair))
                    key.append(row)
                    flip = u == 0 and a == 1
                    other.append((signed(names[u, a, j ^ flip], literal_signs[u] ^ flip), row[1]))
                fixed[tuple(key)] += 1
                changed[tuple(other)] += 1
    assert fixed == changed and all(s == 0 for s in signed_edges.values())
    assert weight_old[0, 1] > 0 > weight_old[2, 3]
    reverse = {v: k[0] for k, v in names.items()}
    for (i, j), count in weighted.items():
        assert count == 12*weight_old[reverse[i], reverse[j]]
    return sum(fixed.values()), len(fixed), len(weighted)


def signed_cores():
    reports = []
    fixtures = ((1, (True,), True, "directions"),
                (280, (True, False)*4, False, "matching"),
                (280, (False,), False, "matching"),
                (896, (False, True), False, "matching"),
                (11, (False,), False, "markers"))
    for r, pattern, complete_marginals, method in fixtures:
        old = cell_chain(pattern)
        base = add_markers(old) if method == "markers" else old
        rows, names, axes = sweep(base, r, complete_marginals)
        observed, hidden = transformed(rows, Random(14019+r))
        source = recover(observed, method)
        copies = check_mapping(source, hidden, names, old)
        score, word, width = source.minimize(len(observed).bit_length()+2)
        assert score == copies*sum(pattern) == ordinary_loss(observed, word)
        assert 32*score < 3*len(observed)
        if complete_marginals:
            with_axes = {abs(hidden[v]): a for v, a in axes.items()}
            assert check_mapping(recover(observed, axes=with_axes), hidden, names, old) == copies
            assert min(abs(value) for marks in edge_counts(source.groups).values() for value in marks.values()) > 0
        physical = []
        if r == 896 or (r == 280 and pattern == (False,)):
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                native, _ = transformed([row for block in blocks for row in block], Random(61270+decorated))
                del blocks
                full, cost, peak = native_minimum(native, method)
                assert cost == score == ordinary_loss(native, full)
                physical.append((len(native), len(full), cost, peak))
        reports.append((r, method, len(observed), len(source.weights), copies, width, score, physical))
    return reports


if __name__ == "__main__":
    print("Complemented sign-label automorphism and exhaustive full pair counts", exact_joint_and_ambiguous_signs())
    print("Anonymous coherent minima and hidden native words", signed_cores())
