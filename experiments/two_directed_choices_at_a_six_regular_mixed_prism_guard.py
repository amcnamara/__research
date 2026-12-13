"""Compile SAT to signed triples with both constants and exactly six uses per name.

Indices within the construction start at zero. Only the emitted clauses use
one-based signed names. The terminal -1 in a path is local to the path graph.
Each entry (v,b,i,j) requires a b at i or j when v is b.
"""

from collections import Counter
from itertools import chain


LOCK = (
    (0,0,1,4), (0,1,3,4), (1,0,2,3), (1,1,2,4), (2,0,5,6),
    (2,1,0,3), (3,0,4,6), (3,1,2,5), (4,0,2,3), (4,1,5,6),
)


def satisfied(word, heads):
    return all(word[u] != b or word[x] == b or word[y] == b for u,b,x,y in heads)


def literal_rows(heads):
    return tuple(((1-2*b)*(u+1), (2*b-1)*(x+1), (2*b-1)*(y+1))
                 for u,b,x,y in heads)


class Routes:
    """Two path graphs on shared literal positions. Each has exactly one exit."""

    def __init__(self, n, clauses, extra=0):
        self.f = tuple(tuple(row) for row in clauses)
        self.n = n
        self.extra = extra
        if n < 1 or extra < 0 or not self.f or any(
            len(c) not in (1,2,3) or any(not 1 <= abs(x) <= n for x in c) for c in self.f
        ):
            raise ValueError("expected at least one nonempty clause of width at most three")
        self.signals = list(chain.from_iterable(self.f))
        self.order = len(self.signals)

        def fresh():
            u = self.order
            self.order += 1
            return u

        self.forks = []
        self.red = red = {}
        self.blue = blue = {}
        red_start = []
        off = 0
        for row in self.f:
            start, end = fresh(), fresh()
            if red_start:
                red[last] = (start,)
            red_start.append(start)
            atoms = tuple(range(off,off+len(row)))
            off += len(row)
            if len(row) <= 2:
                red[start] = atoms
                for u in atoms:
                    red[u] = (end,)
            else:
                i,j,k = atoms
                split,merge = fresh(),fresh()
                red[start] = (i,split)
                red[split] = (j,k)
                red[i] = (end,)
                red[j] = red[k] = (merge,)
                red[merge] = (end,)
                self.forks.append((split,j,k))
            last = end
        red[last] = (-1,)

        by_sign = {x:[] for i in range(1,n+extra+1) for x in (i,-i)}
        for v,x in enumerate(self.signals):
            by_sign[x].append(v)
        self.branches = []
        blue_start = []
        for x in range(1,n+extra+1):
            start, left, right, end = (fresh() for _ in range(4))
            if blue_start:
                blue[last] = (start,)
            blue_start.append(start)
            blue[start] = (left,right)
            self.branches.append((left,right))
            for arm,lit in ((left,x),(right,-x)):
                cur = arm
                for item in by_sign[lit]:
                    blue[cur] = (item,)
                    cur = item
                blue[cur] = (end,)
            last = end
        blue[last] = (-1,)

        def pad(side,root,m):
            while len(side) < m:
                v = fresh()
                side[v] = (root,)
                root = v
            return root
        size = max(len(red),len(blue))
        self.roots = pad(red,red_start[0],size),pad(blue,blue_start[0],size)

    def encode(self, values):
        if len(values) != self.n + self.extra or any(x not in (0,1) for x in values):
            raise ValueError("wrong assignment")
        def val(x):
            return int(values[abs(x)-1]) ^ (x < 0)
        if not all(any(map(val,c)) for c in self.f):
            raise ValueError("rejected assignment")
        v = [int(i in self.red) for i in range(self.order)]
        for i,x in enumerate(self.signals):
            v[i] = val(x)
        for split,j,k in self.forks:
            v[split] = v[j] | v[k]
        for i,(left,right) in enumerate(self.branches):
            v[left] = int(values[i])
            v[right] = 1-v[left]
        return tuple(v)

    def decode(self, bits):
        # The blue (zero) walk forbids the false occurrences of this choice.
        values = tuple(int(bits[left] != 0) for left,right in self.branches)
        if any(bits[left] and bits[right] for left,right in self.branches):
            raise ValueError("missing zero continuation")
        if not all(any(values[abs(x)-1] ^ (x<0) for x in row) for row in self.f):
            raise ValueError("no satisfying decoded word")
        return values


class SixGuard:
    """Complete the two prescribed walks to simple six-regular signed triples."""

    def __init__(self, order, red, blue):
        n = self.order = order
        if len(red[1]) != len(blue[1]):
            raise ValueError("pad the two private path sets to equal size")
        a = n-len(red[1])
        K = n+3
        t = K-1+a
        H = list(LOCK)
        self.rails = rails = [list(range(5+i,5+2*K,2)) for i in (0,1)]
        first = 5+2*K
        self.positions = V = list(range(first,first+n))
        self.pools = pools = [list(range(first+n+i*t,first+n+(i+1)*t)) for i in (0,1)]
        self.N = N = first+n+2*t

        def fill(heads,deficits,bit):
            d = sorted(deficits)
            h = len(heads)
            assert h >= 3 and len(d) == 2*h
            for u,x,y in zip(heads,d[:h],d[h:],strict=True):
                assert x < y and u not in (x,y)
                H.append((u,bit,x,y))

        for k,(root,g) in enumerate((red,blue)):
            bit = 1-k
            r,s = rails[k],rails[1-k]
            P,Q = pools[k],pools[1-k]
            for i in range(K):
                H.append((r[i],bit,s[i],r[i+1] if i+1<K else V[root]))
            need = Counter({u:2 for u in V+s[1:]})
            need[V[root]] -= 1
            blockers = iter(s[1:])
            inactive = s[:]
            for j,u in enumerate(V):
                if j not in g:
                    inactive.append(u)
                    continue
                succ = [V[z] if z != -1 else Q[0] for z in g[j]]
                if len(succ) == 1:
                    succ.append(next(blockers))
                x,y = succ
                H.append((u,bit,x,y))
                for z in succ:
                    if z != Q[0]:
                        need[z] -= 1
            assert min(need.values()) >= 0
            fill(P, list(need.elements()), bit)
            fill(inactive, Q+Q+Q[:2], bit)
            for i in range(t-2):
                H.append((Q[i],bit,Q[i+1],Q[i+2]))
            H.extend([(Q[-2],bit,Q[-1],k),(Q[-1],bit,k,1-k)])
        self.heads = tuple(H)
        self.clauses = literal_rows(H)
        assert len(set((u,b) for u,b,x,y in H)) == len(H) == 2*N
        assert set(Counter(v for x,b,j,k in H for v in (x,j,k)).values()) == {6}
        assert len(set(tuple(sorted((u,x,y))) for u,b,x,y in H)) == 2*N
        assert all(len({u,x,y})==3 for u,b,x,y in H)

    @classmethod
    def compile(cls,n,clauses,extra=0):
        r = Routes(n,clauses,extra)
        g = cls(r.order,(r.roots[0],r.red),(r.roots[1],r.blue))
        g.routes = r
        return g

    def encode(self,values):
        word = [1,0,0,0,1]+[1,0]*len(self.rails[0])
        word += list(self.routes.encode(values))
        word += [0]*len(self.pools[0])+[1]*len(self.pools[1])
        assert len(word)==self.N and satisfied(word,self.heads)
        return tuple(word)

    def decode(self,word):
        if (len(word)!=self.N or any(b not in (0,1) for b in word)
                or not satisfied(word,self.heads)):
            raise ValueError("invalid signed word")
        if len(set(word)) == 1:
            return None
        if tuple(word[:2]) != (1,0):
            raise ValueError("spurious nonconstant word")
        return self.routes.decode([word[v] for v in self.positions])
