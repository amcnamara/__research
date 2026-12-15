"""Find rigid tiles by coloured rows. Contract them without knowing the old labels."""
from collections import defaultdict, Counter
from itertools import permutations
from freezing_six_prism_zeros_by_one_regular_socket_table import TILE
from forcing_every_surviving_triple_in_the_twisted_colouring import tests
from rainbow_matchings_in_the_compact_sat_source import RainbowSource


def schedule():
    # Start in a short cycle. Once a template row touches an image, fill
    # both missing positions in one of two orders, or in the unique order.
    scopes = [(c,J) for c,L in enumerate(TILE) for J in L]
    plans = []
    for i in range(36):
        for seed in [z for z in scopes if i in z[1]]:
            L = [seed]+[x for x in scopes if x!=seed]
            seen = {i}
            ops = []
            while L:
                if ops:
                    L.sort(key=lambda z:-len(seen.intersection(z[1])))
                c,J = L.pop(0)
                v = [j for j in J if j in seen]+[j for j in J if j not in seen]
                k = len(seen.intersection(J))
                assert k
                ops.append((k,c,*v))
                seen.update(J)
            plans.append((tuple(-k for k,*_ in ops),i,ops))
    return min(plans)[1:]


START,OPS = schedule()


def tiles(T):
    V = tests(T)
    q = len(T)//3
    others = [[None]*3 for _ in T]
    for k,J in enumerate(V):
        for i in J:
            others[i][k//q] = tuple(v for v in J if v!=i)
    f = [-1]*36
    used = set()
    def search(t):
        if t==len(OPS):
            yield tuple(f)
            return
        k,c,a,b,d = OPS[t]
        x,y = others[f[a]][order[c]]
        if k==3:
            if (x==f[b] and y==f[d]) or (x==f[d] and y==f[b]):
                yield from search(t+1)
        elif k==2:
            if f[b]==y:
                x,y = y,x
            if x==f[b] and y not in used:
                f[d] = y
                used.add(y)
                yield from search(t+1)
                used.remove(y)
        elif x not in used and y not in used:
            used.update((x,y))
            f[b],f[d] = x,y
            yield from search(t+1)
            f[b],f[d] = y,x
            yield from search(t+1)
            used.remove(x)
            used.remove(y)
    for order in permutations(range(3)):
        for i in range(len(T)):
            f[START] = i
            used.add(i)
            for W in search(0):
                yield order,W
            used.remove(i)

class Fold:
    """A certified collapse. With colours encoded by incidence order, also recover the old chart."""
    def __init__(self,T):
        self.T = T
        parts = list(tiles(T))
        if not parts or 51*len(parts)!=len(T) or len({o for o,J in parts})!=1:
            raise ValueError("no uniform placement")
        self.order = parts[0][0]
        self.fixed = {v:int(i<10) for _,J in parts for i,v in enumerate(J)}
        if len(self.fixed)!=36*len(parts):
            raise ValueError("overlap")
        self.tag = {v:i%3 for _,J in parts for i,v in enumerate(J[10:16])}
        V = tests(T)
        pure = [J for J in V if not set(J).intersection(self.fixed)]
        X = {i for J in pure for i in J}
        if len(pure)!=3*len(parts) or len(X)!=3*len(pure):
            raise ValueError("copied rows")
        links = defaultdict(list)
        tag = {}
        for i,J in enumerate(V):
            names = set(J)-self.fixed.keys()
            k = sum(self.fixed.get(v,0) for v in J)
            if not names and k==1 or len(names)==3:
                continue
            if k or len(names)!=2 or len(names&X)!=1:
                raise ValueError("boundary")
            x, = names&X
            y, = names-X
            links[x].append(y)
            links[y].append(x)
            if i//(len(T)//3)==self.order[0]:
                a, = set(J)-names
                tag[y] = self.tag[a]
        self.tags = tag
        self.links = links
        self.X = X
        owner = {}
        n = 0
        for u in links:
            if u in owner:
                continue
            owner[u] = n
            todo = [u]
            for i in todo:
                for j in links[i]:
                    if j not in owner:
                        owner[j] = n
                        todo.append(j)
            n += 1
        self.owner = owner
        self.n = n
        if len(owner)+len(self.fixed)!=len(T):
            raise ValueError("missing literal")
        self.inc = {i:tuple(sorted(owner[j] for j in J)) for J in pure for i in J}
        counts = Counter(self.inc[i] for i,_,_ in pure)
        if any(len(set(J))!=3 or k%3 for J,k in counts.items()):
            raise ValueError("wrong copy count")
        self.rows = [J for J,k in counts.items() for _ in range(k//3)]

    def chart(self):
        # For old cubic sources with distinct scopes, each left Y sees all
        # three copies of the same scope. Its right counterpart sees two.
        tab = [[None]*3 for _ in range(self.n)]
        palette = [dict() for _ in range(3)]
        for y,c in self.tags.items():
            known = {self.inc[x] for x in self.links[y]}
            if len(known)==1:
                J, = known
                tab[self.owner[y]][c] = palette[c].setdefault(J,len(palette[c]))
        if any(None in row for row in tab) or any(3*len(P)!=self.n for P in palette):
            raise ValueError("no cubic ordering")
        T = list(map(tuple,tab))
        if sorted(map(tuple,tests(T)))!=sorted(self.rows):
            raise ValueError("not a partition")
        return T

    def lift(self,J):
        assert all(len(set(row)&J)==1 for row in self.rows)
        U = {i for i,b in self.fixed.items() if b}
        U.update(i for i,x in self.owner.items() if (x in J)==(i in self.X))
        assert all(len(set(row)&U)==1 for row in tests(self.T))
        return U


class Public:
    """Extended search on compact signed clauses with one optional rare request."""
    def __init__(self,C):
        self.C = C
        self.M = RainbowSource(C)
        self.fold = Fold(self.M.triples)
        self.T = self.fold.chart()
        self.rare = {}
        for i,((r,s),core) in enumerate(zip(self.M.local,self.M.source.cores)):
            a = core.sites[r.bit_length()-1]*(-1 if r&s else 1)
            self.rare[a] = i,True
            self.rare[-a] = i,False

    def search(self,backend,literal=None):
        F = self.fold
        trials = [None]
        if literal is not None:
            i,b = self.rare[literal]
            if i in F.fixed:
                if F.fixed[i]!=b:
                    return False
            else:
                x = F.owner[i]
                if (i in F.X)==b:
                    trials = [x]
                else:
                    trials = [j for j in next(J for J in F.rows if x in J) if j!=x]
        unknown = False
        for a in trials:
            J = backend(self.T,a)
            if J is None:
                unknown = True
            elif J is not False:
                assert a is None or a in J
                W = self.M.old_word(F.lift(set(J)),pay=False)
                assert all(any(W[abs(t)]==int(t>0) for t in row) for row in self.C)
                assert literal is None or W[abs(literal)]==int(literal>0)
                return W
        return None if unknown else False
