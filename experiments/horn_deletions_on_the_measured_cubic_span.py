"""A measured upper bound on variable deletions for hidden Horn signs.

The cost counts variables. Clauses that meet a deleted variable keep all
their other literals in the Horn test. The physical witness must satisfy
every original equation.
"""
from collections import deque
from dataclasses import dataclass
from itertools import combinations

from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from recovering_the_activated_cubic_system_from_one_hidden_map import bits, recover


def corner_list(system):
    return [(m, v) for m, group in system.clauses.items() for v in group]


def conflicts(n, clauses):
    """Uncovered node 2*i+b means the old bit is oriented with zero at b."""
    neighbours = [1 << (i ^ 1) for i in range(2*n)]
    for mask, corner in clauses:
        if mask >= 1 << n or mask < 0 or corner & ~mask:
            raise ValueError("bad old clause")
        nodes = [2*j+((corner >> j) & 1) for j in bits(mask)]
        for x, y in combinations(nodes, 2):
            neighbours[x] |= 1 << y
            neighbours[y] |= 1 << x
    return neighbours


def doubled_lp(graph, alive):
    """Matching size of the bipartite double cover, twice LPVC."""
    left, right = {}, {}
    for root in bits(alive):
        queue = deque([root])
        previous = {}
        free = None
        while queue and free is None:
            u = queue.popleft()
            for v in bits(graph[u] & alive):
                if v in previous:
                    continue
                previous[v] = u
                if v not in right:
                    free = v
                    break
                queue.append(right[v])
        while free is not None:
            u = previous[free]
            right[free] = u
            left[u], free = free, left.get(u)
    return len(left)


def vertex_cover(graph, limit):
    """The standard above-LP branch, using forced LP costs for persistency."""
    full = (1 << len(graph))-1
    todo = [(full, 0, doubled_lp(graph, full))]
    while todo:
        alive, cover, lower = todo.pop()
        if 2*cover.bit_count()+lower > 2*limit:
            continue
        if not lower:
            return cover
        v = max(bits(alive), key=lambda i: (alive & graph[i]).bit_count())
        around = graph[v] & alive
        children = []
        for chosen, remains in (
                (1 << v, alive ^ (1 << v)),
                (around, alive & ~((1 << v) | around))):
            bound = doubled_lp(graph, remains)
            cost = 2*chosen.bit_count()+bound
            assert cost >= lower
            child = (remains, cover | chosen, bound)
            if cost == lower:
                # A half-integral optimum has this integral choice. Some
                # minimum cover agrees with its integral coordinates.
                children = [child]
                break
            children.append(child)
        todo.extend(children)
    return None


def deletions(n, clauses, limit):
    if limit < 0:
        raise ValueError("negative deletion allowance")
    graph = conflicts(n, clauses)
    cover = vertex_cover(graph, n+limit)
    if cover is None:
        return None
    delete = origin = 0
    for i in range(n):
        pair = (cover >> (2*i)) & 3
        assert pair
        if pair == 3:
            delete |= 1 << i
        elif pair == 1:
            origin |= 1 << i
    assert delete.bit_count() <= limit
    assert all((m & ~delete & ~(origin ^ v)).bit_count() <= 1 for m, v in clauses)
    return delete, origin


def horn_word(clauses, delete, origin):
    """Try all settings of deleted bits and propagate each Horn remainder."""
    for assignment in range(1 << delete.bit_count()):
        word = (origin & ~delete) | sum(((assignment >> j) & 1) << i
                                       for j, i in enumerate(bits(delete)))
        while True:
            for m, v in clauses:
                if word & m == v:
                    head = m & ~delete & ~(origin ^ v)
                    if head.bit_count() > 1:
                        raise ValueError("non-Horn deletion")
                    break
            else:
                return word
            if not head:
                break
            # The current word equals the orientation on this single head.
            word ^= head
    return None


@dataclass
class Result:
    answer: str
    word: int | None
    deletion: int | None
    orientation: int | None


def decide(system, limit):
    clauses = corner_list(system)
    split = deletions(system.chart.n, clauses, limit)
    if split is None:
        return Result("OPEN", None, None, None)
    word = horn_word(clauses, *split)
    if word is None:
        return Result("NO", None, *split)
    return Result("YES", system.lift(word), *split)


def numbered_horn(N, rows, limit):
    chart = recover(N, rows)
    for system in presentations(chart):
        result = decide(system, limit)
        if result.answer != "OPEN":
            return result
    return Result("OPEN", None, None, None)
