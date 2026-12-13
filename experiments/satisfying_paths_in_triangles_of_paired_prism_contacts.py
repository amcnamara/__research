"""Binary decisions, disjoint conflicts and a first-true test in the cycle promise.

Every paired component is a triangle. A real flag has a nonempty set
of successors of which one must be selected if the flag is selected.
An inactive flag has no such obligation. Pairing the exits of an alternative
rules out additional suffixes of the rejected path.
"""
from permuted_singletons_on_cycles_of_paired_prism_contacts import CycleContacts


class Route:
    def __init__(self):
        self.next = []
        self.conflicts = []
        self.paired = set()

    def flag(self):
        x = len(self.next)
        self.next.append(())
        return x

    def exclude(self,x,y):
        assert x!=y and not self.paired.intersection((x,y))
        self.conflicts.append((x,y))
        self.paired.update([x,y])
        return x,y

    def step(self,x,*targets):
        assert not self.next[x] and len(targets) in (1,2)
        self.next[x] = targets

    def choose(self,before,paths):
        """Two paths or a balanced tree with four leaves. Return its unique exit."""
        assert len(paths) in (2,4)
        entry = self.exclude(self.flag(),self.flag())
        end = self.exclude(self.flag(),self.flag())
        self.step(before,*entry)
        out = self.flag()
        for i in (0,1):
            now = entry[i]
            if len(paths)>2:
                now = self.choose(now,paths[2*i:2*i+2])
            else:
                for u in paths[i]:
                    self.step(now,u)
                    now = u
            self.step(now,end[i])
            self.step(end[i],out)
        return out

    def accepts(self,chosen):
        return (all(sum(y in chosen for y in self.next[x])==1 for x in chosen)
                and not any(x in chosen and y in chosen for x,y in self.conflicts))


class TrianglePlacement:
    """Place real flags in singleton or conflicting groups, then complete the permutation."""
    def __init__(self,net):
        self.route = net
        self.ids = {}
        vacant = []
        single = [i for i in range(len(net.next)) if i not in net.paired]
        for k,row in enumerate([(i,) for i in single]+net.conflicts):
            # In a singleton group the real vertex is last. Its flag is the
            # first tied contact in right cell 3k, and the other is impossible.
            shift = 3-len(row)
            for j,x in enumerate(row):
                self.ids[x] = 3*k+shift+j
            vacant.extend(range(3*k,3*k+shift))
        self.core = size = len(net.next)+len(vacant)
        self.optional = {}
        sigma = {}
        used = set()
        dead = set(vacant)
        for x,near in enumerate(net.next):
            assert near
            group = self.ids[near[0]]//3
            ports = set(range(3*group,3*group+3))
            requested = {self.ids[a] for a in near}
            assert requested<=ports
            # A target is indexed by the opposite flag, not by a covered one.
            candidates = [k for k in sorted(ports-requested-used)
                          if ports-{k}-requested<=dead]
            if not candidates:
                raise ValueError("impossible incoming pair at a real group")
            k = candidates[0]
            sigma[self.ids[x]] = k
            used.add(k)
        free = sorted(set(range(size))-used)
        for j,(d,k) in enumerate(zip(vacant,free,strict=True)):
            x = size+3*j
            # The other two flags of the auxiliary triangle are self-opposite.
            # They cannot turn on. The real dummy d must then remain off.
            sigma[d],sigma[x],sigma[x+1],sigma[x+2] = x,k,x+1,x+2
            self.optional[x] = k
        self.contacts = CycleContacts.triangle_system(tuple(sigma[i] for i in range(len(sigma))))
        assert self.ids[0]==2

    def available(self,chosen):
        if not self.route.accepts(chosen):
            raise ValueError("not an active path")
        flags = {self.ids[x] for x in chosen}
        free = [x for x,j in self.optional.items() if not flags.isdisjoint(self.contacts.pairs[j])]
        return flags,free

    def flags(self,chosen,index):
        fixed,free = self.available(chosen)
        if not 0<=index<1<<len(free):
            raise ValueError("filling index out of range")
        fixed.update(x for k,x in enumerate(free) if (index>>k)&1)
        self.contacts.modes(fixed)
        return fixed


def tests(clause):
    a,b,c = clause
    # Exactly one of the first three paths is usable on a satisfied clause.
    return ((a,),(-a,b),(-a,-b,c),(a,-a))


class PathFormula:
    def __init__(self,n,clauses,padding=1):
        self.n,self.clauses = n,tuple(map(tuple,clauses))
        self.pad = padding
        assert n>=1 and padding>=1
        assert all(len(c)==3 and all(1<=abs(a)<=n for a in c) for c in self.clauses)
        tag = self.route = Route()
        starts = [tag.flag() for _ in range(padding)]
        for x,y in zip(starts,starts[1:]):
            tag.step(x,y)
        variables = [([],[]) for _ in range(n)]
        decisions = []
        for clause in self.clauses:
            paths = []
            for ask in tests(clause):
                path = []
                for lit in ask:
                    slots = variables[abs(lit)-1]
                    copies = [tag.flag(),tag.flag()]
                    for j in (0,1):
                        slots[j].append(copies[j])
                    x = tag.flag()
                    tag.exclude(x,copies[int(lit<0)])
                    path.append(x)
                path.extend(tag.flag() for _ in range(3-len(path)))
                paths.append(path)
            decisions.append(paths)
        prev = starts[-1]
        self.var = []
        for branches in variables:
            before = prev
            prev = tag.choose(prev,branches)
            self.var.append(tag.next[before][1])
        for branches in decisions:
            prev = tag.choose(prev,branches)
        tag.step(prev,0)
        self.placement = TrianglePlacement(tag)
        self.contacts = self.placement.contacts
        k = len(clauses)
        assert len(tag.next)==padding+5*n+43*k and len(tag.conflicts)==2*n+14*k
        assert self.contacts.n==3*(3*padding+7*n+73*k)
        self.power = padding+2*n+15*k

    def active(self,word):
        def literal(lit):
            return bool(word>>(abs(lit)-1)&1) == (lit>0)
        if not 0<=word<1<<self.n:
            raise ValueError("out-of-range input")
        choices = [(word>>i)&1 for i in range(self.n)]
        for clause in self.clauses:
            j = next((j for j,x in enumerate(clause) if literal(x)),None)
            if j is None:
                raise ValueError("unsatisfied clause")
            choices.extend((j//2,j%2))
        cur,selected = 0,set()
        index = 0
        while cur not in selected:
            selected.add(cur)
            move = self.route.next[cur]
            if len(move)==2:
                cur = move[choices[index]]
                index += 1
            else:
                cur, = move
        assert cur==0 and index==len(choices)
        assert len(selected)==self.pad+3*self.n+17*len(self.clauses)
        fixed,free = self.placement.available(selected)
        assert len(free)==self.power and len(fixed)==len(selected)
        return selected

    def selection(self,word=None,index=0):
        path = set() if word is None else self.active(word)
        flags = self.placement.flags(path,index)
        return self.contacts.selection(flags)

    def decode(self,labels):
        """Return None at the unique default, else (integer assignment, filling rank)."""
        h = self.contacts
        chosen = {i for i in range(h.n) if set(h.labels[h.n+i][3])<=labels}
        if h.selection(chosen)!=set(labels):
            raise ValueError("not a full labelled selection")
        active = {i for i,j in self.placement.ids.items() if j in chosen}
        if not active:
            assert not chosen
            return None
        word = sum(int(v in active)<<i for i,v in enumerate(self.var))
        assert active==self.active(word)
        _,free = self.placement.available(active)
        index = sum(int(x in chosen)<<i for i,x in enumerate(free))
        assert self.placement.flags(active,index)==chosen
        return word,index
