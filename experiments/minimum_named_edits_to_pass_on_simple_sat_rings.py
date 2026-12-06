"""Closest passing SAT word on a signed ring recognized from repeated site pairs."""

from collections import Counter, defaultdict
from itertools import combinations

from check_sat_loss_at_five_row_junctions import literal_masks, loss


def received_cells(rows):
    """Return cyclically ordered home names, boundary first, and all local prices."""
    scopes = [tuple(sorted(map(abs, row))) for row in rows]
    sites = {v for scope in scopes for v in scope}
    if not sites or any(len(set(scope)) != 3 for scope in scopes):
        raise ValueError("expected proper signed triples")
    pairs = Counter(pair for scope in scopes for pair in combinations(scope, 2))
    neighbors = defaultdict(set)
    for (v, w), count in pairs.items():
        if count >= 2:
            neighbors[v].add(w)
            neighbors[w].add(v)
    homes = {}
    owner = {}
    for seed in sorted(sites):
        if seed in owner:
            continue
        stack = [seed]
        home = set()
        while stack:
            v = stack.pop()
            if v not in home:
                home.add(v)
                stack.extend(neighbors[v] - home)
        if len(home) != 9:
            raise ValueError("a repeated-pair component is not a nine-site home")
        homes[seed] = home
        owner.update((v, seed) for v in home)

    banks = defaultdict(list)
    successor = {}
    boundary = {}
    for row in rows:
        groups = Counter(owner[abs(lit)] for lit in row)
        group, count = groups.most_common(1)[0]
        if count < 2:
            raise ValueError("row has no home containing a pair")
        banks[group].append(row)
        if count == 2:
            outer = next(abs(lit) for lit in row if owner[abs(lit)] != group)
            if group in successor or owner[outer] in boundary:
                raise ValueError("repeated incoming or outgoing boundary")
            successor[group] = owner[outer]
            boundary[owner[outer]] = outer
    first = min(homes)
    if len(homes) == 1:
        successor[first] = first
        boundary[first] = first
    if successor.keys() != homes.keys() or boundary.keys() != homes.keys():
        raise ValueError("missing boundary")
    result = []
    visited = set()
    group = first
    while group not in visited:
        visited.add(group)
        if len(banks[group]) != 15:
            raise ValueError("expected fifteen signed clauses per home")
        names = (boundary[group], *sorted(homes[group] - {boundary[group]}))
        index = {name: j + 1 for j, name in enumerate(names)}
        if len(homes) > 1:
            index[boundary[successor[group]]] = 10
        masks = literal_masks(
            tuple(index[abs(lit)] if lit > 0 else -index[abs(lit)] for lit in row)
            for row in banks[group]
        )
        result.append((names, tuple(loss(masks, word) for word in range(1024))))
        group = successor[group]
    if group != first or len(visited) != len(homes):
        raise ValueError("the observed boundaries do not form one cycle")
    return result


def closest_pass(cells, center, allow_complement=True):
    """Minimize Hamming distance over all words strictly below 15k/16 failures."""
    budget = (15 * len(cells) - 1) // 16
    universe = sum(1 << (v - 1) for names, _ in cells for v in names)
    choices = []
    for reference in ((center, center ^ universe) if allow_complement else (center,)):
        tables = []
        for names, prices in cells:
            old = sum(((reference >> (v - 1)) & 1) << j for j, v in enumerate(names))
            table = defaultdict(dict)
            for local, price in enumerate(prices):
                if price > budget:
                    continue
                head, tail = local & 1, local >> 9
                key = tail, price
                value = ((old ^ (local & 511)).bit_count(), local & 511)
                if key not in table[head] or value < table[head][key]:
                    table[head][key] = value
            tables.append(table)
        for start in (0, 1):
            costs = {(start, 0): 0}
            trail = []
            for table in tables:
                following = {}
                parents = {}
                for (head, used), paid in costs.items():
                    for (tail, price), (distance, patch) in table[head].items():
                        key = tail, used + price
                        candidate = paid + distance
                        if key[1] <= budget and (key not in following or candidate < following[key]):
                            following[key] = candidate
                            parents[key] = (head, used), patch
                costs = following
                trail.append(parents)
            terminal = [(cost, key) for key, cost in costs.items() if key[0] == start]
            if not terminal:
                continue
            distance, key = min(terminal)
            word = 0
            for (names, _), parents in zip(reversed(cells), reversed(trail)):
                key, patch = parents[key]
                for j, v in enumerate(names):
                    word |= ((patch >> j) & 1) << (v - 1)
            choices.append((distance, word, reference))
    if not choices:
        raise ValueError("no passing word")
    return min(choices)


def frozen_pass(cells, center, allow_complement=True):
    """Repair the cheapest homes while preserving both of each home's boundary bits."""
    k = len(cells)
    if k == 1:
        return closest_pass(cells, center, allow_complement)
    required = k // 16 + 1
    universe = sum(1 << (v - 1) for names, _ in cells for v in names)
    best = []
    for reference in ((center, center ^ universe) if allow_complement else (center,)):
        buckets = [[] for _ in range(9)]
        for i, (names, prices) in enumerate(cells):
            old = sum(((reference >> (v - 1)) & 1) << j for j, v in enumerate(names))
            next_name = cells[(i + 1) % k][0][0]
            tail = (reference >> (next_name - 1)) & 1
            if prices[old | (tail << 9)] != 1:
                raise ValueError("the frozen repair expects one missed clause in each home")
            cost, patch = min(((old ^ patch).bit_count(), old ^ patch)
                              for patch in range(old & 1, 512, 2) if prices[patch | (tail << 9)] == 0)
            changed = sum(((patch >> j) & 1) << (v - 1) for j, v in enumerate(names))
            buckets[cost].append(changed)
        changes = [patch for bucket in buckets for patch in bucket]
        word = reference
        for patch in changes[:required]:
            word ^= patch
        best.append(((word ^ reference).bit_count(), word, reference))
    return min(best)


def best_center_and_pass(cells):
    """Choose an NAE minimizer and a closest passing word from the measured rows."""
    needed = len(cells) // 16 + 1
    center = amended = 0
    for i, (names, prices) in enumerate(cells):
        if len(cells) == 1:
            # With one home the nominal extra bit is unused and there is no junction.
            candidates = range(512)
            moves = range(9)
        else:
            # All actual shared boundary names are fixed at zero.
            candidates = range(0, 512, 2)
            moves = range(1, 9)
        floor = min(prices[x] + prices[x ^ 1023] for x in candidates)
        options = ((x, x ^ (1 << j)) for x in candidates
                   if prices[x] + prices[x ^ 1023] == floor and prices[x] == 1
                   for j in moves if prices[x ^ (1 << j)] == 0)
        choice = next(options, None)
        if choice is None or floor != 2:
            raise ValueError("missing one-flip NAE-optimal choice on this home")
        old, new = choice
        keep = new if i < needed else old
        for j, name in enumerate(names):
            center |= ((old >> j) & 1) << (name - 1)
            amended |= ((keep >> j) & 1) << (name - 1)
    return center, amended
