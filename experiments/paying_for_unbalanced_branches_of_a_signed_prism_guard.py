"""An additive budget over both signs of each recovered guard variable.

The first attempt retains the old balanced choice, since an admissible branch
is not a certificate for the existence of a full tree below that branch.
"""
from collections import Counter

from branching_on_components_of_a_received_signed_prism_guard import (
    BranchExtension, components, excess, piece_weights, restrictions)
from quadratic_horn_weights_on_signed_pivot_clauses import qhorn_word
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import GuardedPair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard, SignedExtension, require


def budget(e):
    return e*(2*e-1)


def price(branches):
    return sum(budget(excess(piece)) for forest in branches if forest is not None
               for piece in forest)


class CombinedExtension(SignedExtension):
    """Compile the extension test once, with iterative construction and replay."""

    def __init__(self,g):
        self.g = g
        self.stats = Counter()
        self.nodes = []
        costs = self.stats
        bound = budget(excess(g.clauses))
        length = sum(map(len,g.clauses))
        self.roots = self._store(components(g.clauses),0)
        # The list grows at the end. Every child has a higher index.
        for i,(rows,depth) in enumerate(self.nodes):
            costs["depth"] = max(costs["depth"],depth)
            costs["volume"] += sum(map(len,rows))
            freq = Counter(abs(t) for row in rows for t in row)
            names = sorted(freq,key=lambda x:(-freq[x],x))
            weights = piece_weights(names,rows)
            if weights is not None:
                costs["leaves"] += 1
                self.nodes[i] = None,rows,weights
                continue
            limit = budget(excess(rows))
            for x in names:
                costs["probes"] += 1
                parts = restrictions(rows,x)
                cost = price(parts)
                if cost<limit:
                    costs["splits"] += 1
                    costs["drop"] += limit-cost
                    children = tuple(self._store(forest,depth+1) for forest in parts)
                    self.nodes[i] = x,children,None
                    break
            else:
                raise ValueError("no strict combined drop on a non-q-Horn component")
        assert costs["splits"]<=costs["drop"]<=bound
        assert costs["volume"]<=(2*costs["splits"]+1)*length
        assert costs["probes"]<=g.n*costs["splits"]

    def _store(self,forest,depth):
        if forest is not None:
            start = len(self.nodes)
            self.nodes.extend((part,depth) for part in forest)
            return range(start,len(self.nodes))

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        choices = [None]*len(self.nodes)

        def feasible(forest):
            return forest is not None and all(choices[i] is not None for i in forest)

        for i in reversed(range(len(self.nodes))):
            x,data,weights = self.nodes[i]
            if x is None:
                units = tuple((v if pins[v] else -v,) for v in weights if v in pins)
                choices[i] = qhorn_word(data+units,weights)
            else:
                for b in ((pins[x],) if x in pins else (0,1)):
                    if feasible(data[b]):
                        choices[i] = b
                        break
        if not feasible(self.roots):
            return None
        todo = list(self.roots)
        out = dict(pins)
        while todo:
            i = todo.pop()
            x,data,_ = self.nodes[i]
            if x is None:
                out.update(choices[i])
            else:
                out[x] = choices[i]
                todo.extend(data[out[x]])
        assert all(out[x]==b for x,b in pins.items())
        word = tuple(out.get(x,0) for x in range(1,self.g.n+1))
        assert all(any(word[abs(t)-1]==(t>0) for t in row) for row in self.g.clauses)
        return word

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class CombinedPair(GuardedPair):
    """Only a received three-cycle quotient is supplied. Keep the earlier pass."""

    def __init__(self,rec):
        self.rec = rec
        self.g = SignedGuard(rec,allow_rail_first=True)
        pins,left = self.g.propagate(0)
        require(not left and pins.keys()==self.g.names and
                {x for x,b in pins.items() if b}==self.g.default,
                "uncertified unmarked default")
        try:
            self.other = BranchExtension(self.g)
        except ValueError as err:
            if "no balanced variable" not in str(err):
                raise
            self.other = CombinedExtension(self.g)
