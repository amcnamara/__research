"""Find a valid witness from a public total cover by accepting paths of width two."""

from collections import defaultdict, deque


class TwoReadSearch:
    """Each entry is (witness name, sequence of signed one-based read literals).

    Repeated agreeing reads are allowed. For a deterministic verifier distinct
    accepting paths of a single name must describe disjoint subcubes.
    """

    def __init__(self, paths):
        graph = defaultdict(dict)
        self.constant = None
        self.chains = None
        for name, path in paths:
            literals = tuple(dict.fromkeys(path))
            if any(-literal in literals for literal in literals):
                continue
            if len(literals) > 2 or 0 in literals:
                raise ValueError("Expected an accepting path on at most two addresses")
            if not literals:
                self.constant = (name,)
                return
            a, b = literals[0], literals[-1]
            graph[a].setdefault(-b, name)
            graph[b].setdefault(-a, name)

        def path_between(source, target):
            predecessor = {source: None}
            queue = deque([source])
            while queue:
                vertex = queue.popleft()
                if vertex == target:
                    path = [target]
                    while path[-1] != source:
                        path.append(predecessor[path[-1]])
                    return tuple(reversed(path))
                for neighbor in graph.get(vertex, ()):
                    if neighbor not in predecessor:
                        predecessor[neighbor] = vertex
                        queue.append(neighbor)
            return None

        for variable in sorted({abs(literal) for literal in graph}):
            forward = path_between(variable, -variable)
            if forward is None:
                continue
            backward = path_between(-variable, variable)
            if backward is not None:
                self.chains = (backward, forward)
                self.graph = graph
                return
        raise ValueError("Some full input has no valid witness")

    def solve(self, read):
        if self.constant is not None:
            return self.constant[0]
        values = {}

        def truth(literal):
            variable = abs(literal)
            if variable not in values:
                values[variable] = bool(read(variable))
            return values[variable] == (literal > 0)

        variable = self.chains[1][0]
        path = self.chains[truth(variable)]
        left, right = 0, len(path) - 1
        while right - left > 1:
            middle = (left + right) // 2
            if truth(path[middle]):
                left = middle
            else:
                right = middle
        return self.graph[path[left]][path[right]]
