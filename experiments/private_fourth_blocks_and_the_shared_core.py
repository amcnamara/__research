"""Construct the localized word, vary the literal signs, and test the Fano bound."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random


def literal(spins, entry):
    return spins[abs(entry)] if entry > 0 else -spins[abs(entry)]


def block_loss(spins, row):
    return (sum(literal(spins, entry) > 0 for entry in row) - 2) ** 2


def localized_word(blocks, drop_orders=None):
    incidence = Counter(abs(entry) for row in blocks for entry in row)
    assert max(incidence.values()) <= 3
    shared, omitted, triples = set(), [], []
    for i, row in enumerate(blocks):
        assert len(row) == len(set(map(abs, row))) == 4
        private = [j for j, entry in enumerate(row) if incidence[abs(entry)] == 1]
        if not private:
            shared.add(i)
        order = range(3, -1, -1) if drop_orders is None else drop_orders[i]
        drop = next(j for j in order if not private or j in private)
        omitted.append(row[drop])
        triples.append(tuple(entry for j, entry in enumerate(row) if j != drop))
    assert shared
    owner = {}

    def assign_head(i, seen):
        for entry in triples[i]:
            site = abs(entry)
            if site in seen:
                continue
            seen.add(site)
            if site not in owner or assign_head(owner[site], seen):
                owner[site] = i
                return True
        return False

    for i in range(len(triples)):
        assert assign_head(i, set())
    adjacency, predecessors = defaultdict(list), defaultdict(list)
    for head, i in owner.items():
        head_entry = next(a for a in triples[i] if abs(a) == head)
        for a in triples[i]:
            if abs(a) != head:
                sign = -1 if (head_entry > 0) == (a > 0) else 1
                predecessors[abs(a)].append((head, sign))
                adjacency[head].append(abs(a))
                adjacency[abs(a)].append(head)
    spins = {s: 1 for s in incidence}
    unseen = set(adjacency)
    saturated = []
    while unseen:
        stack = [next(iter(unseen))]
        sites = set(stack)
        while stack:
            for neighbor in adjacency[stack.pop()]:
                if neighbor not in sites:
                    sites.add(neighbor)
                    stack.append(neighbor)
        unseen -= sites
        roots = sites - owner.keys()
        if not roots:
            root = next(head for head in sites if owner[head] in shared)
            roots = {root}
            saturated.append((sites, owner[root]))
        queue = deque(roots)
        visited = set(roots)
        while queue:
            parent = queue.popleft()
            for head, sign in predecessors[parent]:
                if head not in visited:
                    spins[head] = sign * spins[parent]
                    visited.add(head)
                    queue.append(head)
        assert visited == sites
    all_omissions = set(map(abs, omitted))
    for sites, i in saturated:
        assert sites.isdisjoint(all_omissions)
        values = {literal(spins, a) for a in triples[i]}
        if values == {literal(spins, omitted[i])}:
            for site in sites:
                spins[site] *= -1
    for i, a in enumerate(omitted):
        if i not in shared:
            wanted = -sum(literal(spins, entry) for entry in triples[i])
            assert wanted in (-1, 1)
            spins[abs(a)] = wanted if a > 0 else -wanted
    losses = [block_loss(spins, row) for row in blocks]
    assert all(cost <= (i in shared) for i, cost in enumerate(losses))
    return losses, len(saturated)


def fano_chain(count):
    rows = []
    connectors = []
    last = 0
    for _ in range(count):
        points = list(range(last + 1, last + 8))
        connector = last + 8
        connectors.append(connector)
        for i in range(7):
            fourth = connector if i == 0 else last + 8 + i
            rows.append(tuple(points[(i + offset) % 7] for offset in (0, 1, 3)) + (fourth,))
        last += 14
    for left, right in zip(connectors, connectors[1:]):
        rows.append((left, right, last + 1, last + 2))
        last += 2
    return rows


def check_plane_lower_bound():
    lines = [tuple((i + j) % 7 for j in (0, 1, 3)) for i in range(7)]
    minima = []
    for values in product((-1, 1), repeat=8):
        # Each ordinary fourth is private. Minimize its raw loss independently.
        loss = sum(len({values[j] for j in line}) == 1 for line in lines[1:])
        plus = sum(values[j] > 0 for j in (*lines[0], 7))
        minima.append(loss + (plus - 2) ** 2)
    assert min(minima) == 1
    return len(minima)


def check():
    rng = Random(1000)
    counts = Counter()
    for size in (2, 3, 12):
        blocks = fano_chain(size)
        assert len(blocks) == 8 * size - 1
        assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(blocks, 2))
        losses, saturated = localized_word(blocks)
        assert sum(losses) == saturated == size
        for _ in range(64):
            signed = [tuple(rng.choice((-1, 1)) * entry for entry in row) for row in blocks]
            orders = [rng.sample(range(4), 4) for _ in blocks]
            losses, saturated = localized_word(signed, orders)
            counts["runs"] += 1
            counts["blocks"] += len(blocks)
            counts["saturated"] += saturated
    local = check_plane_lower_bound()
    print(f"{counts['runs']} signed and reordered chains, {counts['blocks']} blocks, "
          f"{counts['saturated']} saturated components. The three positive chains attained "
          f"all 2, 3 and 12 forced losses. All {local} local boundary words checked.")


if __name__ == "__main__":
    check()
