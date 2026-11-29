"""Deterministic ordinary-clause search on tripartite four-row lifts."""

from collections import Counter
from itertools import combinations

from affine_evidence_on_uniform_perfect_words import restrict_site, sum_quadratic_signs
from affine_product_side_search import solve_rows


def _majority_of_odd_four(forms):
    # On weights one and three the second elementary symmetric polynomial is 0 and 1.
    terms = set()
    for left, right in combinations(forms, 2):
        for a in left:
            for b in right:
                terms.symmetric_difference_update((a | b,))
    return terms


def _choose_parameters(discrepancies, dimension):
    """Minimize the conditional expected number of wrong dependent intercepts."""
    active = (1 << dimension) - 1
    parameters = 0
    for index in range(dimension):
        bit = 1 << index
        active ^= bit
        candidates = [restrict_site(discrepancies, bit, value) for value in (0, 1)]
        # A larger sign sum gives fewer ones. Both branches have equal size.
        scores = [sum(sum_quadratic_signs(active, q) for q in branch)
                  for branch in candidates]
        value = int(scores[1] > scores[0])
        parameters |= value << index
        discrepancies = candidates[value]
    return parameters


def _round_kernel(received, word, directions, site_fibers, failed):
    """Fix even-parity translations by literal loss, without a supplied coloring."""
    by_last = [Counter() for _ in directions]
    forms = [sum(((v >> f) & 1) << j for j, v in enumerate(directions))
             for f in range(len(received.fibers))]
    for row in failed:
        letters = received.letters[3*row:3*row+3]
        characters = [(0, 1)]
        for letter in letters:
            i = letter >> 1
            mask = forms[site_fibers[i]]
            sign = 1 - 2 * (((word >> i) ^ letter) & 1)
            characters += [(m ^ mask, c * sign) for m, c in characters]
        for mask, weight in characters:
            if mask:
                by_last[mask.bit_length()-1][mask] += weight
    parameters = 0
    for j, terms in enumerate(by_last):
        zero_score = sum(weight * (1 - 2*((mask & parameters).bit_count() % 2))
                         for mask, weight in terms.items())
        if zero_score > 0:
            parameters |= 1 << j
    for i, fiber in enumerate(site_fibers):
        word ^= ((forms[fiber] & parameters).bit_count() % 2) << i
    return word


def passing_word(received):
    """Return a named assignment and checked counts on the promised four-row lift."""
    keys = sorted(received.groups, key=received.groups.get)
    odd = [word.bit_count() % 2 for word in received.rhs]
    order = sorted(range(len(keys)), key=odd.__getitem__)
    dirty_degrees = Counter(f for g, edge in enumerate(keys) if odd[g] for f in edge)
    if max(dirty_degrees.values(), default=0) > 2:
        raise ValueError("a fiber meets more than two odd quartets")

    n = len(received.names)
    bits = [1 << i for i in range(n)]
    clean = (received._equation(i, (), bits) for i, g in enumerate(received.group_ids)
             if not odd[g])
    space = solve_rows(clean, n)
    if space is None:
        raise ValueError("the clean quartet equations are inconsistent")
    origin, basis = space
    directions = list(filter(None, basis))
    site_forms = [{1 << j for j, v in enumerate(directions) if (v >> i) & 1}
                  for i in range(n)]
    by_group = [[] for _ in keys]
    for i, g in enumerate(received.group_ids):
        if odd[g]:
            mask, rhs = received._equation(i, (), bits)
            a, b, c = received.letters[3*i:3*i+3]
            terms = site_forms[a >> 1] ^ site_forms[b >> 1] ^ site_forms[c >> 1]
            if ((mask & origin).bit_count() ^ rhs) & 1:
                terms.add(0)
            by_group[g].append(terms)

    targets = [_majority_of_odd_four(forms) for forms in by_group]
    masks = [sum(1 << f for f in edge) for edge in keys]
    pivots = {}
    selected = []
    omitted = []
    for g in order:
        mask, discrepancy = masks[g], targets[g]
        while mask:
            j = mask.bit_length() - 1
            if j not in pivots:
                pivots[j] = mask, discrepancy
                selected.append(g)
                break
            previous, rhs = pivots[j]
            mask ^= previous
            discrepancy = discrepancy ^ rhs
        else:
            if odd[g]:
                omitted.append(discrepancy)

    parameters = _choose_parameters(omitted, len(directions))
    word = origin
    for j, direction in enumerate(directions):
        if (parameters >> j) & 1:
            word ^= direction
    def value(terms):
        return sum((m & parameters) == m for m in terms) % 2

    equations = ((masks[g], value(targets[g])) for g in selected)
    flips, kernel = solve_rows(equations, len(received.fibers))
    index = {name: f for f, pair in enumerate(received.fibers) for name in pair}
    site_fibers = [index[name] for name in received.names]
    for i, f in enumerate(site_fibers):
        word ^= ((flips >> f) & 1) << i
    _, failed = received.evaluate(word)
    word = _round_kernel(received, word, list(filter(None, kernel)), site_fibers, failed)
    loss, final_failed = received.evaluate(word)
    wrong = sum(value(q) for q in omitted)
    odd_count = sum(odd)
    stats = dict(clean=len(keys)-odd_count, odd=odd_count, omitted=len(omitted),
                 wrong=wrong, loss=loss, parity_errors=len(failed))
    if failed != final_failed or len(failed) != odd_count + 2*wrong:
        raise ArithmeticError("literal parity checks disagree with the intercept count")
    if 4*wrong > 3*len(omitted):
        raise ValueError("the quadratics violate the promised witness bound")
    if 4*loss > len(failed):
        raise ValueError("kernel rounding did not certify the required row projections")
    result = {name: (word >> i) & 1 for i, name in enumerate(received.names)}
    return result, stats
