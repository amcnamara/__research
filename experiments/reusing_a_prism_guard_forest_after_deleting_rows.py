"""A single two-sign forest supports arbitrary later clause deletions and pins."""
from collections import Counter

from branching_on_components_of_a_received_signed_prism_guard import (
    components,excess,piece_weights)
from paying_for_unbalanced_branches_of_a_signed_prism_guard import budget
from quadratic_horn_weights_on_signed_pivot_clauses import qhorn_word


def divide(tagged):
    """Log a contradiction, but still process every other surviving row."""
    blockers = frozenset(i for i,c in tagged if not c)
    live = [(i,c) for i,c in tagged if c]
    groups = components(tuple(row for _,row in live))
    owner = {abs(t):a for a,g in enumerate(groups) for c in g for t in c}
    parts = [[] for _ in groups]
    for i,row in live:
        parts[owner[abs(row[0])]].append((i,row))
    return blockers,parts


def restrict_at(tagged,truth):
    return [(i,tuple(t for t in row if t!=-truth)) for i,row in tagged if truth not in row]


def cost(rows):
    return budget(excess(tuple(c for _,c in rows)))


class DeletionForest:
    """Store row occurrences, including empty rows below a failed sign."""
    def __init__(self,clauses):
        self.rows = tuple(clauses)
        self.names = frozenset(abs(t) for c in self.rows for t in c)
        self.nodes = []
        self.roots = self.store(divide(list(enumerate(self.rows))))
        self.splits = 0
        for i,data in enumerate(self.nodes):
            rows = tuple(c for _,c in data)
            freq = Counter(abs(t) for c in rows for t in c)
            names = sorted(freq,key=lambda x:(-freq[x],x))
            weights = piece_weights(names,rows)
            if weights is not None:
                self.nodes[i] = None,data,weights
                continue
            for x in names:
                trials = [divide(restrict_at(data,z)) for z in (-x,x)]
                if sum(cost(part) for _,parts in trials for part in parts)<cost(data):
                    self.nodes[i] = x,tuple(self.store(t) for t in trials),None
                    self.splits += 1
                    break
            else:
                raise ValueError("no deletion-stable branch")
        assert self.splits<=budget(excess(self.rows))

    def store(self,forest):
        blockers,parts = forest
        start = len(self.nodes)
        self.nodes.extend(parts)
        return blockers,range(start,len(self.nodes))

    def solve(self,active,pins):
        answers = [None]*len(self.nodes)

        def ok(forest):
            blockers,indices = forest
            return blockers.isdisjoint(active) and all(answers[j] is not None for j in indices)

        for i in reversed(range(len(self.nodes))):
            x,data,weights = self.nodes[i]
            if x is None:
                live = tuple(c for j,c in data if j in active)
                units = tuple((v if pins[v] else -v,) for v in weights if v in pins)
                answers[i] = qhorn_word(live+units,weights)
            else:
                for b in ((pins[x],) if x in pins else (0,1)):
                    if ok(data[b]):
                        answers[i] = b
                        break
        if not ok(self.roots):
            return None
        out = {x:pins[x] for x in self.names if x in pins}
        todo = list(self.roots[1])
        while todo:
            i = todo.pop()
            x,data,_ = self.nodes[i]
            if x is None:
                out.update(answers[i])
            else:
                out[x] = answers[i]
                todo.extend(data[out[x]][1])
        for x in self.names:
            out.setdefault(x,0)
        assert all(out[x]==pins[x] for x in self.names if x in pins)
        assert all(any(out[abs(t)]==(t>0) for t in self.rows[j]) for j in active)
        return out
