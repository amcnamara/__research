"""Exact checks for implicit SAT phases and search around polarity counts."""

from fractions import Fraction
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def hadamard(values):
    values = list(values)
    width = 1
    while width < len(values):
        for i in range(0, len(values), 2*width):
            for j in range(i, i+width):
                a, b = values[j], values[j+width]
                values[j], values[j+width] = a+b, a-b
        width *= 2
    return values


def phase_controls():
    # Use paired-coordinate bent signs in two dimensions and four dimensions.
    # Check every sign and readout event on four points, and 450 larger pairs.
    checked = 0
    for n in (2, 4):
        size = 1 << n
        left_bits = (1 << (n//2)) - 1
        p = [(-1)**parity((x & left_bits) & (x >> (n//2))) for x in range(size)]
        assert {abs(v) for v in hadamard(p)} == {1 << (n//2)}
        rng = Random(27)
        pairs = product(range(1 << size), repeat=2) if n == 2 else (
            (rng.randrange(1 << size), rng.randrange(1 << size)) for _ in range(450))
        for signs, good in pairs:
            q = [1-2*((signs >> x) & 1) for x in range(size)]
            mass = Fraction(sum(sum(p[x ^ s]*q[x] for x in range(size))**2
                                for s in range(size) if (good >> s) & 1), size*size)
            density = Fraction(good.bit_count(), size)
            disagree = Fraction(2*signs.bit_count()*(size-signs.bit_count()), size*size)
            assert mass <= 3*(density+disagree)
            checked += 1
        for word in range(size):
            q = [p[x ^ word] for x in range(size)]
            assert all(sum(p[x ^ s]*q[x] for x in range(size)) == size*int(s == word)
                       for s in range(size))
    return checked


def satisfied(word, formula):
    return all(word & mask != bad for mask, bad in formula)


def make_grid(side, flips=0):
    # Seven-site unique zero core, followed by a directed square grid.
    lines = {frozenset((i, (i+1) % 7, (i+3) % 7)): i for i in range(7)}
    formula = []
    for triple in combinations(range(7), 3):
        mask = sum(1 << i for i in triple)
        center = lines.get(frozenset(triple))
        formula.append((mask, mask if center is None else 1 << center))

    def site(i, j):
        return 7 + i*side + j

    for i, j in product(range(side), repeat=2):
        child = site(i, j)
        if i and j:
            a, b = site(i-1, j), site(i, j-1)
        elif i >= 2:
            a, b = site(i-1, 0), site(i-2, 0)
        elif j >= 2:
            a, b = site(0, j-1), site(0, j-2)
        elif i or j:
            a, b = site(0, 0), i
        else:
            a, b = 0, 1
        formula.append(((1 << a) | (1 << b) | (1 << child), 1 << child))
    # A redundant true clause uses the opposite polarity of the sink.
    sink = site(side-1, side-1)
    formula.append(((1 << sink) | 20, 1 << 2))
    return 7 + side*side, [(mask, bad ^ (flips & mask)) for mask, bad in formula]


def counts_and_edges(n, formula):
    occ = [[[], []] for _ in range(n)]
    for e, (mask, bad) in enumerate(formula):
        for i in range(n):
            if mask >> i & 1:
                occ[i][(bad >> i & 1) ^ 1].append(e)
    baseline, edges, hard = 0, [], []
    for i, by_sign in enumerate(occ):
        if len(by_sign[0]) == len(by_sign[1]) == 1:
            edges.append((by_sign[0][0], by_sign[1][0], i))
        else:
            hard.append(i)
            baseline |= min((len(rows), bit) for bit, rows in enumerate(by_sign) if rows)[1] << i
    return baseline, hard, edges


def forest_search(n, formula, radius_bound=None):
    baseline, hard, edges = counts_and_edges(n, formula)
    m = len(formula)
    k = m-n
    if radius_bound is None:
        radius_bound = 3*k
    if radius_bound < 0:
        return None, 0
    hard_mask = sum(1 << i for i in hard)
    adjacency = [[] for _ in formula]
    for left, right, i in edges:
        adjacency[left].append((right, i, 1))
        adjacency[right].append((left, i, 0))
    # An edge entry's bit satisfies that edge's *other* endpoint.
    seen, components, fixed_roots = set(), [], []
    spanning = [[] for _ in formula]
    fixed_edge_word = 0
    for first in range(m):
        if first in seen:
            continue
        stack, comp, tree_edges = [first], [], set()
        seen.add(first)
        while stack:
            v = stack.pop()
            comp.append(v)
            for w, i, bit in adjacency[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
                    tree_edges.add(i)
                    spanning[v].append((w, i, bit))
                    spanning[w].append((v, i, 1-bit))
        extra = next(((w, i, bit) for v in comp for w, i, bit in adjacency[v]
                      if i not in tree_edges), None)
        if extra is None:
            components.append(comp)
        else:
            root, i, bit = extra
            fixed_roots.append(root)
            fixed_edge_word |= bit << i
    length = max((sum((formula[v][0] & hard_mask).bit_count() for v in comp)
                  for comp in components), default=0)

    def recurse(word, budget, toggled):
        roots = fixed_roots.copy()
        for comp in components:
            root = next((v for v in comp if (word ^ formula[v][1]) & formula[v][0] & hard_mask), None)
            if root is not None:
                roots.append(root)
                continue
            if not budget:
                return None
            options = set()
            for v in comp:
                options.update(i for i in hard if formula[v][0] >> i & 1)
            for i in sorted(options):
                bit = 1 << i
                if toggled & bit:
                    continue
                result = recurse(word ^ bit, budget-1, toggled | bit)
                if result is not None:
                    return result
            return None
        word |= fixed_edge_word
        for root in roots:
            todo = [(root, -1)]
            while todo:
                v, parent = todo.pop()
                for w, i, bit in spanning[v]:
                    if w != parent:
                        word = (word & ~(1 << i)) | (bit << i)
                        todo.append((w, v))
        assert satisfied(word, formula)
        return word

    # Track toggled sites in a branch to avoid cycling. Within the guaranteed
    # radius there is a successful path with no site flipped twice.
    # Implement the same search at each radius to make small controls cheap.
    for radius in range(min(len(hard), radius_bound)+1):
        result = recurse(baseline, radius, 0)
        if result is not None:
            return result, length
    return None, length


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            col = row.bit_length()-1
            if col in basis:
                row ^= basis[col]
            else:
                basis[col] = row
                break
    return len(basis)


def small_controls():
    rng = Random(99)
    unique = 0
    for n in (3, 4, 5):
        scope = [sum(1 << i for i in triple) for triple in combinations(range(n), 3)]
        for _ in range(400):
            center = rng.randrange(1 << n)
            formula = []
            for j in range(rng.randrange(n, 10*n)):
                mask = rng.choice(scope)
                bad = rng.choice([v & mask for v in range(1 << n) if (v ^ center) & mask])
                formula.append((mask, bad))
            words = [v for v in range(1 << n) if satisfied(v, formula)]
            if words != [center]:
                continue
            m = len(formula)
            baseline, hard, _ = counts_and_edges(n, formula)
            assert sum((baseline ^ center) >> i & 1 for i in hard) <= 3*(m-n)
            two = sum(((center ^ bad) & mask).bit_count() == 2 for mask, bad in formula)
            assert n-rank([mask for mask, _ in formula]) <= two <= m-n
            guess, _ = forest_search(n, formula)
            assert guess == center
            unique += 1
    return unique


def multiplicity_controls():
    rng = Random(187)
    formulas, word_checks, negative, cyclic = 0, 0, 0, 0
    for n in range(3, 7):
        scopes = [sum(1 << i for i in triple) for triple in combinations(range(n), 3)]
        for _ in range(180):
            m = rng.randint(1, 3*n)
            formula = [(mask, rng.randrange(1 << n) & mask)
                       for mask in (rng.choice(scopes) for _ in range(m))]
            if any(not any((mask >> i) & 1 for mask, _ in formula) for i in range(n)):
                continue
            models = {w for w in range(1 << n) if satisfied(w, formula)}
            if not models:
                continue
            baseline, hard, edges = counts_and_edges(n, formula)
            k = m-n
            f_values = []
            for w in models:
                f = sum((w ^ (1 << i)) in models for i in range(n))
                f_values.append(f)
                counts = [sum(bool(((w ^ bad) & mask) & (1 << i)) for mask, bad in formula)
                          for i in range(n)]
                distance = sum(((baseline ^ w) >> i) & 1 for i in hard)
                assert distance <= 3*k + 2*f + 2*counts.count(0) <= 3*k + 4*f
                repaired = w
                for i in range(n):
                    if counts[i] == 0:
                        repaired ^= 1 << i
                assert repaired in models
                assert sum(((baseline ^ repaired) >> i) & 1 for i in hard) <= 3*(k+f)
                word_checks += 1
            assert 1 << sum(f_values) <= len(models)**len(models)
            chosen, _ = forest_search(n, formula, 3*(k + len(models).bit_length()-1))
            assert chosen in models
            formulas += 1
            negative += k < 0
            parents = list(range(m))
            def root(v):
                while parents[v] != v:
                    v = parents[v]
                return v
            for left, right, _ in edges:
                a, b = root(left), root(right)
                if a == b:
                    cyclic += 1
                    break
                parents[b] = a
    assert negative and cyclic
    return formulas, word_checks, negative, cyclic


def ternary_parity(triple):
    mask = sum(1 << i for i in triple)
    return [(mask, sum(bit << i for bit, i in zip(bits, triple)))
            for bits in product((0, 1), repeat=3) if sum(bits) % 2]


def encoding_controls():
    pairs = 0
    for ell in range(3, 9):
        # Enforce even parity by a prefix-XOR chain of ternary parity tables.
        n = ell
        formula = []
        prefix = 0
        for i in range(1, ell-2):
            formula += ternary_parity((prefix, i, n))
            prefix = n
            n += 1
        formula += ternary_parity((prefix, ell-2, ell-1))
        models = [w for w in range(1 << n) if satisfied(w, formula)]
        visible = {(w & ((1 << ell)-1)) for w in models}
        assert len(models) == len(visible) == 1 << (ell-1)
        assert all(not parity(v) for v in visible)
        assert len(formula)-n == 2*ell-5
        for a, b in combinations(visible, 2):
            assert (a ^ b).bit_count() <= 15*(len(formula)-n)
            pairs += 1

    # All three visible sites are opposite degree-two copies, each in its own
    # two-vertex clause tree.  The hidden shadows furnish the ternary parity.
    ell = 3
    n = 2*ell+7
    formula = ternary_parity((3, 4, 5))
    lines = {frozenset((i, (i+1) % 7, (i+3) % 7)): i for i in range(7)}
    for triple in combinations(range(7), 3):
        mask = sum(1 << i for i in triple)
        center = lines.get(frozenset(triple))
        formula.append((mask << 6, (mask if center is None else 1 << center) << 6))
    for i in range(ell):
        x, shadow = 1 << i, 1 << (i+3)
        formula.extend([((1 << 6) | x | shadow, x), ((1 << 7) | x | shadow, shadow)])
    models = [w for w in range(1 << n) if satisfied(w, formula)]
    assert len(models) == 4 and {w & 7 for w in models} == {0, 3, 5, 6}
    _, hard, edges = counts_and_edges(n, formula)
    assert {i for _, _, i in edges} == {0, 1, 2}
    for x, y in combinations(models, 2):
        changed = sum(sum(bool(mask & (1 << i)) for mask, _ in formula)
                      for i in hard if (x ^ y) & (1 << i))
        assert 2*((x ^ y) & 7).bit_count() <= changed <= 18*(len(formula)-n)
        pairs += 1
    return pairs


if __name__ == '__main__':
    print('Exact bent good-event bounds', phase_controls())
    print('Unique raw controls', small_controls())
    print('Few-model formulas, words, negative surpluses, cyclic graphs', *multiplicity_controls())
    print('Parity encoding model-pair controls', encoding_controls())
    for side in (2, 5, 13):
        n = 7 + side*side
        secret = Random(side).randrange(1 << n)
        n, formula = make_grid(side, secret)
        assert len(set(mask for mask, _ in formula)) == len(formula)
        assert all(any((mask & ~bad) >> i & 1 for mask, bad in formula)
                   and any(bad >> i & 1 for mask, bad in formula) for i in range(n))
        baseline, hard, _ = counts_and_edges(n, formula)
        assert all(i in hard and (baseline ^ secret) >> i & 1 for i in range(7))
        assert max(sum(bool(mask & (1 << i)) for mask, _ in formula) for i in range(n)) <= 18
        word, width = forest_search(n, formula)
        assert word == secret
        print('Grid', side, 'variables', n, 'clauses', len(formula), 'contracted width', width)
