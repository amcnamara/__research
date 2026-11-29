"""Sample and verify small sensitive blocks of a robust sparse-oracle decision."""

from itertools import combinations


def is_minimal_change(known, extra, decide):
    base = decide(known)
    if not extra or decide(known | extra) == base:
        return False
    for size in range(1, len(extra)):
        for subset in combinations(extra, size):
            if decide(known | frozenset(subset)) != base:
                return False
    return True


def first_change(known, depth, decide, legal, sample_address):
    """A sample returns a sparse address or None for another tag or a padded slot."""
    base = decide(known)
    extra = frozenset()
    for _ in range(depth):
        address = sample_address(known | extra)
        if address is None or address in known or address in extra:
            return None
        extra = extra | {address}
        current = known | extra
        if not legal(current):
            return None
        if decide(current) != base:
            return extra if is_minimal_change(known, extra, decide) else None
    return None


def trial_count(queries, depth, error_bits):
    """Sufficient independent trials for omission probability at most 2**(-error_bits)."""
    if min(queries, depth) == 0:
        return 0
    bound = (72 * queries * queries) ** depth
    return bound * (bound.bit_length() + error_bits + 1)


def collect_changes(known, depth, decide, legal, sample_address, trials):
    found = set()
    for _ in range(trials):
        block = first_change(known, depth, decide, legal, sample_address)
        if block is not None:
            found.add(tuple(sorted(block)))
    return tuple(sorted(found))


def disjoint_cover(blocks):
    """The union of a maximal disjoint subfamily intersects each listed block."""
    union = set()
    chosen = []
    for block in sorted(blocks):
        if union.isdisjoint(block):
            chosen.append(block)
            union.update(block)
    return tuple(chosen), tuple(sorted(union))


def simulate_sparse_decision(decide, find_blocks, membership):
    """The supplied block finder must cover every possible change at the current list."""
    known = frozenset()
    negative = set()
    reads = 0
    while True:
        _, cover = disjoint_cover(find_blocks(known))
        found = set()
        for address in cover:
            if address in negative:
                continue
            reads += 1
            if membership(address):
                found.add(address)
            else:
                negative.add(address)
        if not found:
            return decide(known), reads
        known = known | found


def integer_fractional_cover(blocks, cost_bound):
    """Return integer counts and a denominator for a fractional hitting set."""
    if not blocks:
        return {}, 1
    _, integral = disjoint_cover(blocks)
    cost = min(cost_bound, len(integral))
    addresses = sorted({x for block in blocks for x in block})
    incident = {x: [i for i, block in enumerate(blocks) if x in block] for x in addresses}
    denominator = len(blocks).bit_length()
    steps = 4 * cost * denominator
    weights = [1 << steps] * len(blocks)
    counts = {x: 0 for x in addresses}
    for _ in range(steps):
        selected = max(addresses, key=lambda x: sum(weights[i] for i in incident[x]))
        counts[selected] += 1
        for i in incident[selected]:
            weights[i] //= 2
    return {x: count for x, count in counts.items() if count}, denominator


def simulate_with_fractional_covers(decide, find_blocks, membership, sparsity, queries):
    known = frozenset()
    seen = set()
    multiplier = 8 * 36 * queries ** 2
    while len(known) < sparsity and queries:
        blocks = find_blocks(known)
        counts, _ = integer_fractional_cover(blocks, 36 * queries ** 2)
        ordered = sorted(counts.keys() - seen, key=lambda x: (-counts[x], x))
        additions = set()
        limit = multiplier * (sparsity - len(known))
        for index, x in enumerate(ordered[:limit], 1):
            seen.add(x)
            if membership(x):
                additions.add(x)
            if index <= multiplier * len(additions):
                known = known | additions
                break
        else:
            break
    return decide(known), len(seen)
