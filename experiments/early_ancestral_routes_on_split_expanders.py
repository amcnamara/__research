"""Force a specified early ancestry with literal repair marks on the original split frontend."""

from collections import defaultdict, deque
from dataclasses import dataclass

from transmission_ancestry_in_the_native_split_walk import LabelledRepair


@dataclass(frozen=True)
class Route:
    marks: tuple
    arrivals: tuple
    sites: tuple
    cells: tuple


class ExternalLanes:
    def __init__(self, model, k):
        self.model = model
        self.k = k
        owner = {v-1: old for old, fiber in model.fibers.items() for v in fiber}
        self.edges = defaultdict(dict)
        self.arcs = defaultdict(dict)
        self.internal_p = defaultdict(list)
        for lane in range(4):
            for j in range((8+2*lane)*k, (10+2*lane)*k):
                tail, head, _ = model.effective[j]
                old = owner[-tail-1]
                site, target = (old-1)//2, (owner[head-1]-1)//2
                self.arcs[site].setdefault(target, {})[old] = j
                if lane in (1, 3):
                    self.edges[site][old] = j, target
        self.in_cycle = {row[1]-1: j for j, row in enumerate(model.effective) if len(row) == 2}
        for j, row in enumerate(model.effective):
            if j < 8*k:
                self.internal_p[j//8].append(j)
            elif len(row) == 2:
                old = owner[abs(row[0])-1]
                if old <= 2*k:
                    self.internal_p[(old-1)//2].append(j)
                elif old > 4*k:
                    self.internal_p[(old-4*k-1)//3].append(j)

    def generate(self, initial, start, hops):
        if hops < 1 or not 0 <= start < 2*self.k:
            raise ValueError("expected a starting site and a positive hop count")
        route = [start]
        for _ in range(hops):
            _, next_site = next(iter(self.edges[route[-1]].values()))
            route.append(next_site)
        return self.follow(initial, route)

    def follow(self, initial, route):
        if len(route) < 2 or any(v not in self.arcs[u] for u, v in zip(route, route[1:])):
            raise ValueError("the sites must form a nonempty directed route")
        start = route[0]
        proc = LabelledRepair(self.model, initial, self.k)
        sites, cells, marks, arrivals = [start], [], [], []
        lane = next((v for v in sorted(self.edges[start])
                     if any(proc.state.bits[i-1] for i in self.model.fibers[v])), None)
        if lane is None:
            raise ValueError("the specified starting site has no live core occurrence")
        cells.append(proc.cells.cell[self.model.fibers[lane][0]-1])

        def move(j, choice):
            if proc.state.true[j]:
                raise AssertionError("the prescribed effective row must actually be false")
            marks.append((j, choice))
            proc.update(j, choice)

        crossings = 0
        for target in route[1:]:
            row_index = self.arcs[sites[-1]][target][lane]
            row = self.model.effective[row_index]
            tail = -row[0]-1
            arrival = row[2]-1
            target_cell = proc.cells.cell[arrival]
            if target_cell == cells[-1]:
                assert target < self.k
                clearing = self.internal_p[target]
            else:
                clearing = proc.cells.internal[target_cell]
            before = len(marks)
            while True:
                j = next((v for v in clearing if not proc.state.true[v]), None)
                if j is None:
                    break
                mark = next(i for i, v in enumerate(self.model.effective[j]) if v < 0)
                move(j, mark)
            assert len(marks)-before <= 48
            missing = []
            pos = tail
            while not proc.state.bits[pos]:
                missing.append(pos)
                pos = proc.state.prev[pos]
                if pos == tail:
                    raise AssertionError("the protected donor fiber lost its live seed")
            for pos in reversed(missing):
                move(self.in_cycle[pos], 1)
            assert proc.age[tail] == crossings
            move(row_index, 2)
            crossings += int(cells[-1] != target_cell)
            assert proc.age[arrival] == crossings and len(marks)-before <= 55
            arrivals.append((len(marks), arrival))
            sites.append(target)
            cells.append(target_cell)
            lane = 2*target+2
        return Route(tuple(marks), tuple(arrivals), tuple(sites), tuple(cells))

    def paths_from(self, active):
        """Shortest directed routes from any live site; each discovered site keeps its actual parent."""
        parent = {site: None for site in active}
        frontier = deque(parent)
        while frontier:
            site = frontier.popleft()
            for other in self.arcs[site]:
                if other not in parent:
                    parent[other] = site
                    frontier.append(other)
        return parent


def plant_return(arcs, k, start, pairs):
    """Close an alternating path by exchanging two endpoints in the fourth matching."""
    if pairs < 2 or len(arcs) != 4*k or not 0 <= start < k:
        raise ValueError("expected four matchings and at least two alternating pairs")
    forward = dict(arcs[k:2*k])
    back = dict(arcs[3*k:])
    inverse = {v: q for q, v in back.items()}
    site = start
    path = [site]
    for _ in range(pairs):
        q = forward[site]
        site = back[q]
        path.extend((q, site))
    external = inverse[start]
    if len(set([external, *path])) != len(path)+1:
        raise ValueError("the two removed edges must end a simple path")
    fresh = ((path[-2], start), (external, path[-1]))
    undirected = {frozenset(e) for e in arcs}
    if any(frozenset(e) in undirected for e in fresh):
        raise ValueError("switching would introduce a parallel edge")
    result = list(arcs)
    for before, after in zip(((path[-2], path[-1]), (external, start)), fresh):
        result[result.index(before, 3*k)] = after
    return result, tuple(path[:-1])
