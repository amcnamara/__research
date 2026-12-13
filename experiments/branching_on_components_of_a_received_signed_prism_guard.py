"""Construct a component backdoor tree from numbered clauses of a double-split guard.

Only permanent chart decisions at leaves and genuine literal restrictions at
internal nodes enter the feasibility oracle. Clause occurrences retain their
multiplicity for the balancing test. Missing inputs are free in that branch.
"""
from collections import Counter,defaultdict

from conditional_implication_moments import restrict
from quadratic_horn_weights_on_signed_pivot_clauses import qhorn_word
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import GuardedPair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard,SignedExtension,chart,require


def excess(clauses):
    return sum(max(len(row)-2,0) for row in clauses)


def components(clauses):
    """Return tuples of rows on disjoint supports. None means an empty clause."""
    at = defaultdict(list)
    for j,row in enumerate(clauses):
        if not row:
            return None
        for literal in row:
            at[abs(literal)].append(j)
    used = set()
    result = []
    for first in range(len(clauses)):
        if first in used:
            continue
        todo = [first]
        used.add(first)
        part = []
        while todo:
            k = todo.pop()
            part.append(clauses[k])
            for literal in clauses[k]:
                for j in at.pop(abs(literal),()):
                    if j not in used:
                        used.add(j)
                        todo.append(j)
        result.append(tuple(part))
    return tuple(result)


def piece_weights(names,clauses):
    """Compress the local identifiers only during recognition."""
    rank = {x:i+1 for i,x in enumerate(names)}
    tiny = tuple(tuple(rank[abs(lit)]*(1 if lit>0 else -1) for lit in row)
                 for row in clauses)
    try:
        w = chart(len(rank),tiny)
    except ValueError as why:
        if "outside q-Horn" not in str(why):
            raise
        return None
    return {v:w[j] for v,j in rank.items()}


def restrictions(rows,x):
    return tuple(components(restrict(rows,{x:b})) for b in (0,1))


def balanced(children,parent):
    return all(2*excess(part)<=parent
               for forest in children if forest is not None for part in forest)


class Node:
    """One nonempty connected component. A bad first balanced choice may cause abstention."""

    def __init__(self,rows,stats,depth):
        self.rows = rows
        freq = Counter(abs(lit) for row in rows for lit in row)
        self.names = tuple(sorted(freq,key=lambda x:(-freq[x],x)))
        stats["depth"] = max(stats["depth"],depth)
        stats["nodes"]+=1
        stats["volume"]+=sum(map(len,rows))
        self.weights = piece_weights(self.names,rows)
        if self.weights is not None:
            stats["leaves"]+=1
            self.split = None
            return
        value = excess(rows)
        assert value>0
        for x in self.names:
            stats["probes"]+=1
            branches = restrictions(rows,x)
            if balanced(branches,value):
                self.split = x
                stats["splits"]+=1
                stats["charge"]+=value
                self.children = tuple(build(forest,stats,depth+1) for forest in branches)
                return
        raise ValueError("no balanced variable on a non-q-Horn component")

    def answer(self,pins):
        x = self.split
        if x is None:
            units = tuple((i if pins[i] else -i,) for i in self.names if i in pins)
            return qhorn_word(self.rows+units,self.weights)
        for b in ((pins[x],) if x in pins else (0,1)):
            result = join(self.children[b],pins)
            if result is not None:
                result[x] = b
                return result


def build(forest,stats,depth):
    if forest is not None:
        return tuple(Node(rows,stats,depth) for rows in forest)


def join(forest,pins):
    if forest is not None:
        out = {}
        for node in forest:
            w = node.answer(pins)
            if w is None:
                return None
            out.update(w)
        return out


class BranchExtension(SignedExtension):
    """Compile once, then test arbitrary primary pins without recompiling."""

    def __init__(self,g):
        self.g = g
        self.stats = Counter()
        e = excess(g.clauses)
        self.roots = build(components(g.clauses),self.stats,0)
        assert self.stats["depth"]<=e.bit_length()
        assert self.stats["charge"]<=2*e*e-e
        assert self.stats["volume"]<=max(1,4*e)*sum(map(len,g.clauses))

    def solve(self,pins):
        require(all(1<=x<=self.g.n and b in (0,1) for x,b in pins.items()),"bad pin")
        out = join(self.roots,pins)
        if out is None:
            return None
        assert all(x not in out or out[x]==b for x,b in pins.items())
        out.update(pins)
        result = tuple(out.get(x,0) for x in range(1,self.g.n+1))
        assert all(any(result[abs(t)-1]==(t>0) for t in row) for row in self.g.clauses)
        return result

    def extension(self,prefix=()):
        return self.solve(dict(enumerate(prefix,1)))


class ComponentPair(GuardedPair):
    """Apply on a ReceivedJoin with no supplied splitters, allowing the two front rails."""

    def __init__(self,rec):
        self.rec = rec
        self.g = SignedGuard(rec,allow_rail_first=True)
        pins,left = self.g.propagate(0)
        require(not left and pins.keys()==self.g.names and
                {x for x,b in pins.items() if b}==self.g.default,
                "uncertified unmarked default")
        self.other = BranchExtension(self.g)
