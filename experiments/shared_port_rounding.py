"""Exact checks for pinned positive triples and correlated one- and two-port proposals."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from balanced_projection_residual import LABELS, WORDS, distance


TRUE_ROWS = tuple(t for t in WORDS if any(t))
ONE = (1, 1, 1)


def bounded_compositions(total, parts):
    for cuts in combinations(range(total + parts - 1), parts - 1):
        boundaries = (-1, *cuts, total + parts - 1)
        yield tuple(v-u-1 for u, v in zip(boundaries, boundaries[1:]))


def check_table(weights, floor):
    """The seven triple masses can be assigned to representatives of the ten symbols."""
    total = sum(weights.values())
    one = Fraction(weights.get(ONE, 0), total)
    r = [Fraction(sum(w*t[j] for t, w in weights.items()), total) for j in range(3)]
    assert 2*one <= sum(r)-1
    if min(r) >= floor and max(r) <= 1-floor and max(r)-min(r) <= floor/4:
        for marginal in r:
            assert marginal-one >= 3*floor/8
            assert one/marginal <= 1-3*floor/(8*(1-floor))
        return True
    return False


def check_marginal_bounds():
    floor = Fraction(1, 4)
    total = feasible = 0
    for masses in bounded_compositions(10, 7):
        weights = dict(zip(TRUE_ROWS, masses))
        feasible += check_table(weights, floor)
        total += 1
    # These meet the sharper 3p/8 absolute one-port slack with equality.
    for j in range(3):
        weights = {ONE: 19}
        for k in range(3):
            weights[tuple(int(i == k) for i in range(3))] = 3 if k == j else 5
        assert check_table(weights, floor)
        assert Fraction(3, sum(weights.values())) == 3*floor/8
    assert check_table(Counter(LABELS), floor)
    return total, feasible, 3


def conditioned_probability(weights, ports, bits):
    compatible = [t for t in weights if all(t[j] == b for j, b in zip(ports, bits))]
    denominator = sum(weights[t] for t in compatible)
    if not denominator:
        return None
    return Fraction(weights.get(ONE, 0) if ONE in compatible else 0, denominator)


def check_port_conditionals():
    canonical = Counter(LABELS)
    odd = {t: 1 for t in TRUE_ROWS if sum(t) % 2}
    maximum = [Fraction(0)]*3
    checks = 0
    for size in range(3):
        for ports in combinations(range(3), size):
            for bits in product((0, 1), repeat=size):
                q = conditioned_probability(canonical, ports, bits)
                other = conditioned_probability(odd, ports, bits)
                assert q is not None and other is not None
                assert q <= Fraction(1, 2)
                maximum[size] = max(maximum[size], q)
                if size == 2:
                    assert other == int(bits == (1, 1))
                checks += 1
    assert maximum == [Fraction(1, 10), Fraction(1, 5), Fraction(1, 2)]
    return checks


def pinned_block(k):
    """Positive primary pins with distinct private variables for each four-clause pin."""
    clauses = []
    for i in range(k):
        for negate_u, negate_v in product((0, 1), repeat=2):
            clauses.append(((i, 0), (k + 2*i, negate_u), (k + 2*i + 1, negate_v)))
    positive = list(combinations(range(k), 3))
    clauses.extend(tuple((i, 0) for i in triple) for triple in positive)
    return clauses, tuple(range(4*k, len(clauses)))


def truth(clause, word):
    return tuple(word[i] ^ sign for i, sign in clause)


def complete_row(target, current, index):
    """Select a label through one shared port on a mixed row, two on 111."""
    port = index % 3
    if target != ONE:
        assert any(target)
        flip = current[port] ^ target[port]
        return tuple(x ^ flip for x in target)
    # Odd parity has one completion of each assignment to the other two ports.
    a, b = (port+1) % 3, (port+2) % 3
    bits = list(current)
    bits[port] = 1 ^ bits[a] ^ bits[b]
    return tuple(bits)


def plane_ports(target):
    if sum(target) % 2:
        return (0, 1, 2)
    assert sum(target) == 2
    return (target.index(1), target.index(0))


def complete_plane(target, current, index):
    ports = plane_ports(target)
    pivot = ports[index % len(ports)]
    result = list(current)
    result[pivot] = 1 ^ (sum(current[p] for p in ports if p != pivot) % 2)
    return tuple(result)


def check_affine_tables():
    cases = 0
    for target in TRUE_ROWS:
        ports = plane_ports(target)
        plane = {t for t in WORDS if sum(t[i] for i in ports) % 2}
        assert len(plane) == 4 and target in plane and (0, 0, 0) not in plane
        for index, pivot in enumerate(ports):
            table = Counter()
            for t in WORDS:
                if t[pivot] != 0:
                    continue
                output = complete_plane(target, t, index)
                assert all(output[j] == t[j] for j in range(3) if j != pivot)
                table[output] += 1
                cases += 1
            assert table == Counter(plane)
            assert all(sum(t[p] for t in table) == 2 for p in range(3))
    return cases


def check_shared_hidden(k, affine=False):
    clauses, _ = pinned_block(k)
    count = 3*k
    # Each nonzero binary form has a fair image. Distinct forms are pairwise independent.
    d = count.bit_length()
    forms = list(range(1, count+1))
    target = tuple(int(i < k) for i in range(count))
    label_tables = [Counter() for _ in clauses]
    alias_ids = {t: tuple(i for i, row in enumerate(LABELS) if row == t) for t in TRUE_ROWS}
    losses = []
    ones = [0]*count
    completion = complete_plane if affine else complete_row
    for h in range(1 << d):
        word = tuple(x ^ ((h & form).bit_count() % 2) for x, form in zip(target, forms))
        for j, bit in enumerate(word):
            ones[j] += bit
        loss = 0
        for i, clause in enumerate(clauses):
            actual = truth(clause, word)
            suggestion = completion(truth(clause, target), actual, i)
            loss += distance(actual, suggestion)
            # A separate fair alias coin splits any duplicate truth triple exactly.
            labels = alias_ids[suggestion]
            for alias in (0, 1):
                label_tables[i][labels[alias % len(labels)]] += 1
        losses.append(loss)
    assert all(n == 1 << (d-1) for n in ones)
    assert losses[0] == 0
    for i, clause in enumerate(clauses):
        row = truth(clause, target)
        if affine:
            ports = plane_ports(row)
            expected = {t: Fraction(1, 4) for t in TRUE_ROWS if sum(t[p] for p in ports) % 2}
        elif row == ONE:
            expected = {t: Fraction(1, 4) for t in TRUE_ROWS if sum(t) % 2}
        else:
            expected = {row: Fraction(1, 2), tuple(1-x for x in row): Fraction(1, 2)}
        for j, pattern in enumerate(LABELS):
            assert Fraction(label_tables[i][j], 2 << d) == (
                expected.get(pattern, Fraction(0))/len(alias_ids[pattern]))
        for p in range(3):
            assert sum(n for j, n in label_tables[i].items() if LABELS[j][p]) == 1 << d
    # Identical blocks may reuse H and the same local forms. Their scores add for
    # every seed, so the single H=0 event passes for any number of repeated blocks.
    for repeats in (1, 2, 7, 64):
        assert sum(repeats*loss == 0 for loss in losses) == losses.count(0)
    return len(clauses), d, sum(loss == 0 for loss in losses)


def check_kept_anchors(k):
    clauses, anchors = pinned_block(k)
    # Off the fixed anchor, optimize each symbol among all ten labels.
    local_minimum = {t: min(distance(t, row) for row in LABELS) for t in WORDS}
    optima = {(anchor, j, copies): 3*len(clauses)*2
              for anchor in anchors for j in range(10) for copies in (1, 2)}
    examined = 0
    for word in product((0, 1), repeat=3*k):
        rows = [truth(c, word) for c in clauses]
        baseline = sum(local_minimum[t] for t in rows)
        for anchor in anchors:
            for j, label in enumerate(LABELS):
                fixed_loss = distance(rows[anchor], label)
                for copies in (1, 2):
                    # Keep one particular copy of this anchor and optimize all others.
                    cost = copies*baseline - local_minimum[rows[anchor]] + fixed_loss
                    key = (anchor, j, copies)
                    optima[key] = min(optima[key], cost)
                    examined += 1
    for (_, j, _), minimum in optima.items():
        assert minimum == LABELS[j].count(0)
    return sum(bool(minimum) for minimum in optima.values()), len(optima), examined


def nae_failure(row):
    return int(len(set(row)) == 1)


def best_plane_loss(t):
    # The two permitted planes require t[0]+t[1]=1 or t[0]+t[2]=1.
    return min(int(t[0] == t[j]) for j in (1, 2))


def check_nae_gadgets():
    for t in WORDS:
        negated = tuple(1-bit for bit in t)
        assert best_plane_loss(t) == nae_failure(t)
        native = 2*sum(min(distance(row, label) for label in LABELS) for row in (t, negated))
        restricted = 2*sum(best_plane_loss(row) for row in (t, negated))
        assert native == 2*nae_failure(t) and restricted == 4*nae_failure(t)
    for a, b, c, ref in product((0, 1), repeat=4):
        assert min(nae_failure((a, b, s)) + nae_failure((1-s, c, ref))
                   for s in (0, 1)) == nae_failure((a, b, c, ref))
    for left, right, z in WORDS:
        score = sum(nae_failure((left, 1-right, bit)) for bit in (z, 1-z))
        assert score == (left != right)
    return 8, 16, 8


def check_signed_sparse_lift():
    # A triangle of clause references tied by three private synchronization pairs.
    clauses = (((0, 0), (1, 1), (2, 0)),
               ((1, 0), (2, 1), (3, 1)),
               ((3, 0), (0, 1), (2, 1)))
    edges = ((0, 1), (1, 2), (2, 0))
    lifted = minima = 0
    for word in product((0, 1), repeat=4):
        rows = [truth(c, word) for c in clauses]
        for refs in WORDS:
            optimized = 2*(len(clauses) + len(edges)) + 1
            for private in WORDS:
                split = []
                for (a, b, c), ref, s in zip(rows, refs, private):
                    split.extend(((a, b, s), (1-s, c, ref)))
                for glue in WORDS:
                    all_rows = split.copy()
                    for (i, j), z in zip(edges, glue):
                        all_rows.extend(((refs[i], 1-refs[j], z), (refs[i], 1-refs[j], 1-z)))
                    loss = sum(nae_failure(row) for row in all_rows)
                    assert sum(best_plane_loss(row) for row in all_rows) == loss
                    optimized = min(optimized, loss)
                    lifted += 1
            signed_loss = sum(nae_failure((*t, r)) for t, r in zip(rows, refs))
            assert optimized == signed_loss + sum(refs[i] != refs[j] for i, j in edges)
            if len(set(refs)) == 1:
                represented = tuple(x ^ refs[0] for x in word)
                assert optimized == sum(not any(truth(c, represented)) for c in clauses)
            minima += 1
    return lifted, minima


def check_uniform_three_ports(k, reuse_colors):
    clauses, _ = pinned_block(k)
    count = 3*k
    colors = list(range(count))
    if reuse_colors:
        neighbors = [set() for _ in range(count)]
        for c in clauses:
            for (a, _), (b, _) in combinations(c, 2):
                neighbors[a].add(b)
                neighbors[b].add(a)
        for v in range(count):
            forbidden = {colors[u] for u in neighbors[v] if u < v}
            colors[v] = next(i for i in range(count) if i not in forbidden)
    ncolors = max(colors)+1
    high = 1 << (ncolors-1).bit_length()
    forms = [high | color for color in range(ncolors)]
    hidden_states = 2*high
    for c in clauses:
        assert len({colors[v] for v, _ in c}) == 3
    for triple in combinations(forms, 3):
        patterns = Counter(tuple((h & f).bit_count() % 2 for f in triple)
                           for h in range(hidden_states))
        assert patterns == {t: hidden_states//8 for t in WORDS}

    target = tuple(int(i < k) for i in range(count))
    aliases = {t: [i for i, row in enumerate(LABELS) if row == t] for t in WORDS}
    tables = [Counter() for _ in clauses]
    certified = 0
    for h in range(hidden_states):
        word = tuple(x ^ ((h & forms[color]).bit_count() % 2)
                     for x, color in zip(target, colors))
        raw = [truth(c, word) for c in clauses]
        for u in range(1, 6):
            for j in range(10):
                loss = 0
                for i, row in enumerate(raw):
                    copies = aliases[row]
                    if u <= 2*len(copies):
                        symbol = copies[j % len(copies)]
                    else:
                        symbol = j
                    tables[i][symbol] += 1
                    loss += distance(row, LABELS[symbol])
                if h == 0 and u <= 2:
                    assert loss == 0
                    certified += 1
    atoms = hidden_states*5*10
    assert certified == 20
    assert all(table == {j: atoms//10 for j in range(10)} for table in tables)
    return ncolors, hidden_states, atoms, Fraction(certified, atoms)


if __name__ == "__main__":
    print("Rational tables, qualifying tables, sharp-slack examples:", *check_marginal_bounds())
    print("Canonical and odd table conditionals:", check_port_conditionals())
    print("Shared-seed local tables, seed bits, perfect seeds:", *check_shared_hidden(4))
    print("Bad anchor optima, all anchor optima, candidate costs:", *check_kept_anchors(4))
    print("Affine targets, pivot and free-input combinations:", len(TRUE_ROWS), check_affine_tables())
    print("Shared-seed affine tables, seed bits, perfect seeds:", *check_shared_hidden(4, affine=True))
    print("Two-plane identities, four-to-two minima, signed equality rows:", *check_nae_gadgets())
    print("Signed sparse lifts and fixed-source/reference minima:", *check_signed_sparse_lift())
    for reuse in (False, True):
        print("Three-port colors, hidden states, atoms and certified mass:",
              *check_uniform_three_ports(4, reuse))
