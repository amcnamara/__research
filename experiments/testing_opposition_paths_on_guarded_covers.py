"""Bounded-degree adjacency access for testing first/second opposition on all guard covers."""

from collections import deque


class OppositionPaths:
    """Subdivide each retained equation into its own path of length two or three."""

    def __init__(self, oracle):
        self.oracle = oracle
        self.sheets = oracle.sheets
        self.degree = oracle.types-1
        self.vertices = 2*self.sheets*(1+self.degree)

    def neighbor(self, v, slot):
        if not 0 <= v < self.vertices or not 0 <= slot < self.degree:
            raise ValueError("invalid vertex or adjacency slot")
        s = self.sheets
        if v < 2*s:
            kind,value = divmod(v,s)
            t = self.oracle.read(slot,kind,value,True)
            shift = 1 ^ (slot&1) ^ ((slot>>1)&1)
            return 2*s+2*(slot*s+t)+kind*shift
        h,side = divmod(v-2*s,2)
        j,t = divmod(h,s)
        shift = 1 ^ (j&1) ^ ((j>>1)&1)
        if slot >= 2 or (side and not shift):
            return None
        if not side and not slot:
            return self.oracle.read(j,0,t)
        if side == 0 and shift:
            return v+1
        if side == 1 and slot == 0:
            return v-1
        return s+self.oracle.read(j,1,t)

    def exact_certificate(self):
        """Explore all actual adjacencies for a finite control and extract an odd simple cycle."""
        parent = {}
        colors = {}
        for root in range(self.vertices):
            if root in parent:
                continue
            parent[root],colors[root] = None,0
            work = deque([root])
            while work:
                v = work.popleft()
                for slot in range(self.degree if v < 2*self.sheets else 2):
                    u = self.neighbor(v,slot)
                    if u is None:
                        continue
                    if u not in parent:
                        parent[u],colors[u] = v,1-colors[v]
                        work.append(u)
                    elif colors[v] == colors[u]:
                        first,second = [],[]
                        x = v
                        while x is not None:
                            first.append(x)
                            x = parent[x]
                        first_index = {node:i for i,node in enumerate(first)}
                        x = u
                        while x not in first_index:
                            second.append(x)
                            x = parent[x]
                        cycle = first[:first_index[x]+1] + list(reversed(second))
                        if len(cycle)%2 != 1:
                            raise ArithmeticError("the returned path must close with odd length")
                        rows = tuple(sorted({(z-2*self.sheets)//2 for z in cycle if z>=2*self.sheets}))
                        return cycle,rows
        return (),()


def round_first_shores(rows, sheets, bits):
    """Try both common complements and optimally complete each third-shore site."""
    if not 0 <= bits < 1 << (2*sheets):
        raise ValueError("invalid assignment of the first two shores")
    best,word = len(rows)+1,None
    for flip in (0,(1<<(2*sheets))-1):
        xy = bits ^ flip
        cost = [[0,0] for _ in range(sheets)]
        for a,b,c in rows:
            if ((xy>>(abs(a)-1)&1) == (a<0) and (xy>>(abs(b)-1)&1) == (b<0)):
                cost[abs(c)-2*sheets-1][int(c<0)] += 1
        loss = sum(min(pair) for pair in cost)
        if loss < best:
            z = sum(int(right < left)<<i for i,(left,right) in enumerate(cost))
            best,word = loss,xy | z << (2*sheets)
    return best,word
