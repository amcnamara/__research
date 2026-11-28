"""Find disjoint source/receiver neighborhoods in the printed four-matching walk."""

from dataclasses import dataclass


@dataclass(frozen=True)
class ReceiverNeighborhood:
    source: int
    child: int
    other_target: int
    next_target: int
    sink: int

    @property
    def sites(self):
        return frozenset((self.source, self.child, self.other_target, self.next_target, self.sink))

    @property
    def targets_and_sink(self):
        return {self.other_target, self.next_target, self.sink}


def outgoing_lanes(arcs, k):
    lanes = [[] for _ in range(2*k)]
    for u, v in arcs:
        lanes[u].append(v)
    if any(len(row) != 2 or row[0] == row[1] for row in lanes):
        raise ValueError("expected two distinct outgoing matching lanes per site")
    return lanes


def receiver_neighborhood(lanes, k, source):
    child, other = lanes[source]
    next_target = lanes[child][0]
    empty_q = other if other >= k else next_target
    result = ReceiverNeighborhood(source, child, other, next_target, lanes[empty_q][0])
    if result.targets_and_sink & {source, child} or len(result.sites) < 4:
        raise ValueError("the four matching lanes must form a simple oriented graph")
    return result


def pack_sources(lanes, k, active):
    """Greedily pack vertex-disjoint neighborhoods rooted at currently active sites."""
    taken, neighborhoods = set(), []
    for source in sorted(active):
        candidate = receiver_neighborhood(lanes, k, source)
        if taken.isdisjoint(candidate.sites):
            neighborhoods.append(candidate)
            taken.update(candidate.sites)
    return neighborhoods
