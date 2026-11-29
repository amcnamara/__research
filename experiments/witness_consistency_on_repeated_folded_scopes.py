"""Join anonymous feasible bank choices using only their shared signed query names."""

from collections import deque
from itertools import combinations


def members(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length()-1
        bits ^= low


class ProjectionGame:
    """Each local label lists one active side per incident, globally named bank."""

    def __init__(self, relations):
        self.labels = [tuple(sorted(words)) for _, words in relations]
        self.full = [(1 << len(labels))-1 for labels in self.labels]
        self.edges = [dict() for _ in relations]
        positions = [{v: k for k, v in enumerate(scope)} for scope, _ in relations]
        for i, j in combinations(range(len(relations)), 2):
            common = sorted(positions[i].keys() & positions[j].keys())
            if not common:
                continue
            patterns = []
            for node in (i, j):
                indices = [positions[node][v] for v in common]
                patterns.append([tuple(label[k] for k in indices) for label in self.labels[node]])
            for source, target, left, right in ((i, j, *patterns), (j, i, *reversed(patterns))):
                fibers = {}
                for b, pattern in enumerate(right):
                    fibers[pattern] = fibers.get(pattern, 0) | (1 << b)
                self.edges[source][target] = [fibers.get(pattern, 0) for pattern in left]

    def arc(self, domains, changed):
        """Propagate unary restrictions across the entire shared pattern on each edge."""
        domains = list(domains)
        if not all(domains):
            return None
        pending = deque(changed)
        while pending:
            j = pending.popleft()
            for i in self.edges[j]:
                allowed = self.edges[i][j]
                live = sum(1 << a for a in members(domains[i]) if allowed[a] & domains[j])
                if not live:
                    return None
                if live != domains[i]:
                    domains[i] = live
                    pending.append(i)
        return domains

    def arc_word(self):
        domains = self.arc(self.full, range(len(self.labels)))
        if domains is None:
            return None
        for i in range(len(domains)):
            if domains[i].bit_count() == 1:
                continue
            for a in members(domains[i]):
                trial = domains.copy()
                trial[i] = 1 << a
                reduced = self.arc(trial, [i])
                if reduced is not None:
                    domains = reduced
                    break
            else:
                return None
        return [mask.bit_length()-1 for mask in domains]

    def path(self, domains=None):
        """Compute the largest path-consistent subrelations, including diagonal supports."""
        n = len(self.labels)
        if domains is None:
            domains = self.full
        pairs = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    pairs[i, i] = [(1 << a) & domains[i] for a in range(len(self.labels[i]))]
                elif j in self.edges[i]:
                    pairs[i, j] = self.edges[i][j].copy()
                else:
                    pairs[i, j] = [self.full[j]] * len(self.labels[i])
        changed = True
        while changed:
            changed = False
            for (i, j), rows in pairs.items():
                for k in range(n):
                    left, right = pairs[i, k], pairs[k, j]
                    for a, live in enumerate(rows):
                        remaining = live
                        for c in members(left[a]):
                            remaining &= ~right[c]
                            if not remaining:
                                break
                        if remaining:
                            rows[a] -= remaining
                            changed = True
        return pairs

    def path_word(self):
        def reduce(domains):
            pairs = self.path(domains)
            return [sum(pairs[i, i]) for i in range(len(self.labels))]

        domains = reduce(self.full)
        if not all(domains):
            return None
        for i in range(len(domains)):
            if domains[i].bit_count() == 1:
                continue
            for a in members(domains[i]):
                trial = domains.copy()
                trial[i] = 1 << a
                reduced = reduce(trial)
                if all(reduced):
                    domains = reduced
                    break
            else:
                return None
        return [mask.bit_length()-1 for mask in domains]

    def labels_for(self, chosen):
        result = [self.labels[i][a] for i, a in enumerate(chosen)]
        for i, neighbors in enumerate(self.edges):
            for j, allowed in neighbors.items():
                if not allowed[chosen[i]] >> chosen[j] & 1:
                    raise ArithmeticError("a returned pair disagrees on a shared bank")
        return result


def repeated_word(relations):
    game = ProjectionGame(relations)
    for mode, solve in (("arc", game.arc_word), ("path", game.path_word)):
        chosen = solve()
        if chosen is not None:
            raw = {}
            for label, (_, witnesses) in zip(game.labels_for(chosen), relations):
                raw.update(witnesses[label])
            return raw, mode
    raise ValueError("consistency did not produce a total assignment")
