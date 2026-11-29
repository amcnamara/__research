"""Exact checks for row-error erasure and Gibbs profiles on small-rank physical systems."""

from collections import defaultdict

from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from grouped_tree_selection import insert
from synthesizing_pauli_clause_updates import binary_system, parity


def trace_flips(rows, syndrome, threshold):
    """Trace the first-time insertions of the ordinary greedy decoder."""
    residual = syndrome
    attempted = 0
    flips = []
    while residual:
        for i, row in enumerate(rows):
            if (row & residual).bit_count() >= threshold:
                nxt = residual ^ row
                if nxt.bit_count() >= residual.bit_count():
                    raise ValueError("the threshold must strictly decrease syndrome weight")
                flips.append(i)
                attempted ^= 1 << i
                residual = nxt
                break
        else:
            break
    return attempted, residual, flips


def erasure_fidelity(rows, target, amplitude):
    """Return rational squared joint fidelity to the ideal clean signed syndrome state."""
    n = len(rows)
    accepted = {}
    folded = defaultdict(int)
    for e in sorted(range(1 << n), key=int.bit_count):
        s = row_sum(rows, e)
        accepted.setdefault(s, e)
        folded[s] += (-1)**parity(e & target)*amplitude**e.bit_count()
    norm = (1+amplitude**2)**n
    good = sum(amplitude**(2*e.bit_count()) for e in accepted.values())/norm
    overlap = sum(c*(-1)**parity(accepted[s] & target)*amplitude**accepted[s].bit_count()
                  for s, c in folded.items())
    folded_norm = sum(c*c for c in folded.values())
    fidelity = overlap**2/(norm*folded_norm)
    activity = 2*amplitude/(1+amplitude**2)
    kernel = [d for d in range(1 << n) if not row_sum(rows, d)]
    collisions = sum(activity**d.bit_count() for d in kernel if d)
    signed = sum((-1)**parity(d & target)*activity**d.bit_count() for d in kernel)
    if signed != folded_norm/norm or 1-fidelity > 16*(1-good+collisions):
        raise ArithmeticError("signed normalization or the erasure bound failed")
    return fidelity, 1-good, collisions


def small_gibbs_word(rows, target, variables, weight, rng, rank_cap=12):
    """Draw exactly by integer weights, then choose a uniform high-site preimage."""
    state = {}
    columns = []
    for v in range(variables):
        col = sum(((row >> v) & 1) << i for i, row in enumerate(rows))
        if insert(state, col):
            columns.append(col)
        if len(columns) > rank_cap:
            raise ValueError("rank exceeds the exact control cap")
    words = [row_sum(columns, k) for k in range(1 << len(columns))]
    masses = []
    for y in words:
        misses = (y ^ target).bit_count()
        masses.append(weight.numerator**misses*weight.denominator**(len(rows)-misses))
    total = sum(masses)
    ticket = rng.randrange(total)
    for y, mass in zip(words, masses, strict=True):
        if ticket < mass:
            break
        ticket -= mass
    particular, kernel = binary_system([(row, (y >> i) & 1) for i, row in enumerate(rows)], variables)
    high = particular ^ row_sum(kernel, rng.getrandbits(len(kernel)))
    return high, y, dict(zip(words, masses, strict=True))


def tree_partition(tree, leaves, capacity):
    """Cut original tree edges until each piece contains fewer than twice capacity leaves."""
    if capacity < 1:
        raise ValueError("the leaf capacity must be positive")
    remaining = set(tree)
    parts = []
    while True:
        root = next(v for v in sorted(remaining) if len(set(tree[v]) & remaining) <= 1)
        parent = {root: None}
        order = [root]
        for u in order:
            for v in tree[u]:
                if v in remaining and v not in parent:
                    parent[v] = u
                    order.append(v)
        size = {v:int(v in leaves) for v in order}
        for v in reversed(order[1:]):
            size[parent[v]] += size[v]
        if size[root] < 2*capacity:
            parts.append(remaining & leaves)
            return parts
        top = next(v for v in reversed(order) if size[v] >= capacity)
        pocket = {top}
        for v in order:
            if parent[v] in pocket:
                pocket.add(v)
        if not capacity <= len(pocket & leaves) < 2*capacity:
            raise ArithmeticError("a binary-tree pocket missed the prescribed range")
        parts.append(pocket & leaves)
        remaining -= pocket
