"""Certify a one-way switch of a marker in a three-partite perfect matching.

The only solver inputs are indexed triples and the index of the marked one.
The default and physical orientation enter when compiling the rounded coin.
"""

from collections import Counter,defaultdict
from fractions import Fraction as F

from two_route_marker_odds_without_counting_prism_completions import MarkerBounds

ON,OFF = 1,2


class ExactOne:
    def __init__(self,n,slots):
        self.n = n
        self.uses = [[] for _ in range(n)]
        for row in slots:
            for i in row:
                self.uses[i].append(row)

    def propagate(self,state,requests):
        """Input state is already propagated, or include every initial unit."""
        state = state.copy()
        stack = list(requests)
        while stack:
            i,p = stack.pop()
            if state[i]:
                if state[i]!=p:
                    return None
                continue
            state[i] = p
            for row in self.uses[i]:
                if p==ON:
                    stack.extend((j,OFF) for j in row if j!=i)
                else:
                    left = [j for j in row if state[j]!=OFF]
                    if not left:
                        return None
                    if len(left)==1:
                        stack.append((left[0],ON))
        return state

    def forced(self,m,rounds,stats,arm):
        t = self.propagate(bytearray(self.n),[(m,ON if arm else OFF)])
        if t is None:
            return None
        stats['unit'] = t.count(ON)
        for _ in range(rounds):
            todo = []
            for i in range(self.n):
                if not t[i]:
                    for p in (ON,OFF):
                        stats['tests']+=1
                        if self.propagate(t,[(i,p)]) is None:
                            todo.append((i,3-p))
            if not todo:
                break
            t = self.propagate(t,todo)
            if t is None:
                return None
            stats['rounds']+=1
        return frozenset(i for i,x in enumerate(t) if x==ON)

def replacements(rows,hit,columns,old,marker,budget,stats):
    """Enumerate connected exchanges through marker, capped by binary choices.

    An alternative touching an old triple evicts the whole triple. Each
    uncovered endpoint of an evicted triple has at most two alternatives.
    Keep the endpoint indices even when two rows have the same occupants.
    """
    uses = defaultdict(set)
    for i in hit:
        for j in rows[i]:
            if j in columns:
                uses[j].add(i)
    alternatives = columns-old
    if marker in old:
        pending = [({marker},set(),set(),0)]
    elif marker in alternatives:
        evicted = {i for r in uses[marker] for i in rows[r] if i in old}
        pending = [(evicted,{marker},uses[marker],0)]
    else:
        return
    while pending:
        evicted,added,covered,depth = pending.pop()
        stats['nodes']+=1
        stats['depth'] = max(stats['depth'],depth)
        holes = sorted(set().union(*(uses[i] for i in evicted))-covered)
        if not holes:
            yield (old-evicted)|added
            continue
        best = None
        for r in holes:
            options = [j for j in rows[r] if j in alternatives and not uses[j]&covered]
            if best is None or len(options)<len(best):
                best = options
        extra = int(len(best)>1)
        if depth+extra>budget:
            stats['truncated']+=1
            continue
        for j in reversed(best):
            new = {i for s in uses[j] for i in rows[s] if i in old}
            pending.append((evicted|new,added|{j},covered|uses[j],depth+extra))


class NoSwitch(ValueError):
    pass


class ForcedSwitch:
    def __init__(self,triples,marker,*,arm=True,rounds=2,budget=None,limit=2):
        self.triples = tuple(map(tuple,triples))
        self.marker = marker
        n = len(self.triples)
        if not 0<=marker<n or not 0<=rounds<=n or limit<1:
            raise ValueError("bad argument")
        if budget is None:
            budget = 3*n.bit_length()
        if not 0<=budget<=3*n.bit_length():
            raise ValueError("use at most logarithmic branching depth")
        rows = defaultdict(list)
        for j,t in enumerate(self.triples):
            if len(t)!=3:
                raise ValueError("need labelled triples")
            for k,v in enumerate(t):
                rows[k,v].append(j)
        self.rows = tuple(tuple(r) for r in rows.values())
        if any(len(r)!=3 for r in self.rows):
            raise ValueError("need degree three")
        self.stats = stats = Counter()
        self.arm = bool(arm)
        self.old = old = ExactOne(n,self.rows).forced(marker,rounds,stats,self.arm)
        self.switches = []
        if old is None:
            return
        stats['forced'] = len(old)
        # Keep row identity even if the surviving label lists coincide.
        self.affected = hit = {i for i,r in enumerate(self.rows) if not old.isdisjoint(r)}
        self.columns = columns = {j for j in range(n)}
        for i,r in enumerate(self.rows):
            if i not in hit:
                columns.difference_update(r)
        for q in replacements(self.rows,hit,columns,old,marker,budget,stats):
            assert (marker in q)!=self.arm and q<=columns
            assert all(len(q.intersection(r))==int(i in hit)
                       for i,r in enumerate(self.rows))
            self.switches.append(frozenset(q))
            if len(self.switches)>=limit:
                break
        if not self.switches:
            raise NoSwitch("no certified switch found")

    def transport(self,selected,k=0):
        w = frozenset(selected)
        if (self.old is None or not self.old<=w or (self.marker in w)!=self.arm or
            any(len(w.intersection(r))!=1 for r in self.rows)):
            raise ValueError("expected a matching on the certified arm")
        return (w-self.old)|self.switches[k]

    def interval(self,default):
        default = frozenset(default)
        n = len(self.triples)
        if any(len(default.intersection(r))!=1 for r in self.rows):
            raise ValueError("invalid supplied default")
        if self.old is None:
            return (F(not self.arm),)*2
        witness = ((self.marker in default)==self.arm or
                   any(s<=default for s in self.switches))
        k = 1+len(self.switches)
        e = F(1,1<<n)
        lo,hi = (e,F(1,k)) if witness else (F(0),(1-e)/k)
        return (lo,hi) if self.arm else (1-hi,1-lo)

    def coin(self,model):
        if self.triples!=tuple(model.triples) or self.marker!=model.marker:
            raise ValueError("wrong measured program")
        n = len(self.triples)
        if n%3:
            raise ValueError("nonintegral shore size")
        p = self.interval(range(0,n,3))
        coin = MarkerBounds("switch",(),(),(F(0),F(1)),p,n).coin(model)
        assert coin.error<F(1,4)
        return coin


def either_arm(triples,marker,**kwargs):
    triples = tuple(triples)
    try:
        return ForcedSwitch(triples,marker,**kwargs)
    except NoSwitch:
        return ForcedSwitch(triples,marker,arm=False,**kwargs)


def draw_numbered(clauses,pins,observations,tap,rng,*,weight=None):
    from packed_numbered_prism_three_cycle_inputs import PackedReader
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    model = ReceivedJoin(PackedReader(clauses),pins,observations,tap,weight=weight)
    return either_arm(model.triples,model.marker).coin(model).draw(rng)
