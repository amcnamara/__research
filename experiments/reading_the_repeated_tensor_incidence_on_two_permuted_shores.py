"""Recover the old XOR path orders and the repeated coordinates from signed incidence.

The path and chain parser accepts only certificates. It does not guess an
entire matrix template. Its final small entry implements the previous 2-bit
Hadamard tensor projection. The general tensor and its constants are in the note.
"""
from collections import defaultdict
from itertools import product

import numpy as np

from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import (
    infer,require,Refusal)
from global_moment_test_for_a_prescribed_cubic_syndrome import (
    extend_binary,pin_tests,gram_screen)


def xor(seq):
    value = 0
    for x in seq:
        value ^= x
    return value


def three(memory,i):
    return memory[i,0],memory[i,1],memory[i,2]


def incidence(rows):
    n = len(rows)
    require(rows.shape==(n,3) and rows.dtype==np.int32 and 0<n<2**30,"shape")
    require(0<=rows.min() and rows.max()<n and np.all(rows[:,0]<rows[:,1])
            and np.all(rows[:,1]<rows[:,2]),"sorted triples")
    require(np.all(np.bincount(rows.ravel(),minlength=n)==3),"column degrees")
    return (np.argsort(rows.ravel(),kind="stable")//3).astype(np.int32)


def zero_groups(rows,adj,rhs):
    """Twins have the same three checks. Their third entries are all forced."""
    twins = []
    n = len(rows)
    for i in range(0,n,100000):
        s = slice(i,min(i+100000,n))
        a = adj[s]
        x = np.arange(s.start,s.stop)
        for y in rows[a[:,0]].T:
            pick = (y>x)&(a==adj[y]).all(axis=1)
            twins.extend(zip(x[pick].tolist(),y[pick].tolist()))
    seen = set()
    taps = {}
    outer = set()
    inc = adj.data
    checks = rows.data
    for a,b in twins:
        at = three(inc,a)
        third = [xor(three(checks,j))^a^b for j in at]
        row, = set.intersection(*(set(three(inc,x)) for x in third))
        require(set(third)==set(three(checks,row)) and len(set(third))==3,"bad twin")
        u = xor(rhs[j] for j in at)^rhs[row]
        for j,x in zip(at,third):
            k, = set(three(inc,x))-{j,row}
            taps[x] = rhs[j]^u
            outer.add(k)
        seen.update([a,b,*third])
    require(len(seen)==5*len(twins),"overlapping twin groups")
    short = {j:(tuple(x for x in three(checks,j) if x not in taps),
                xor(taps.get(x,0) for x in three(checks,j))^rhs[j]) for j in outer}
    return short


def components(short):
    """Binary components, keeping the RHS-dependent parity at every incidence."""
    graph = defaultdict(list)
    for row,r in short.values():
        if len(row)==2:
            x,y = row
            graph[x].append((y,r))
            graph[y].append((x,r))
        else:
            require(len(row)==1,"short-row arity")
            graph[row[0]]
    signed = {}
    sizes = []
    for v in graph:
        if v in signed:
            continue
        label = len(sizes)
        signed[v] = (label,0)
        todo = [v]
        size = 0
        while todo:
            x = todo.pop()
            size+=1
            for y,r in graph[x]:
                value = label,signed[x][1]^r
                if y not in signed:
                    signed[y] = value
                    todo.append(y)
                require(signed[y]==value,"inconsistent binary phase")
        sizes.append(size)
    return signed,sizes


def paths_and_tails(full,boundary,sizes):
    """Series carries have two ternary uses and a two-site equality component."""
    big = {j for j,size in enumerate(sizes) if size>=16}
    at = defaultdict(list)
    for j,row in full.items():
        for x in row:
            at[x].append(j)
    graph = defaultdict(list)
    for x,js in at.items():
        if len(js)==2 and sizes[boundary[x][0]]==2:
            a,b = js
            graph[a].append(b)
            graph[b].append(a)
    paths = []
    for j in graph:
        if len(graph[j])!=1:
            continue
        p = [j]
        while True:
            more = [x for x in graph[p[-1]] if len(p)==1 or x!=p[-2]]
            if not more:
                break
            require(len(more)==1,"forked carry chain")
            p.append(more[0])
        if p[-1]<p[0]:
            continue
        tokens = [tuple(boundary[x][0] for x in full[t] if boundary[x][0] in big) for t in p]
        if ([len(q) for q in tokens]==[2]+[1]*(len(p)-2)+[2] and
                len(set(x for row in tokens for x in row))==len(tokens)+2):
            paths.append(tokens)
    return paths,big


def terminal_candidates(rows,adj,short,local):
    inc = adj.data
    checks = rows.data
    full = {}
    for j in {i for x in local for i in three(inc,x) if i not in short}:
        cols = three(checks,j)
        if all(x in local for x in cols):
            full[j] = cols
    terminals = {}
    for j,cols in full.items():
        exposed = {}
        for x in cols:
            support = [i for i in three(inc,x) if i!=j and i not in short and i not in full]
            if support:
                require(len(support)==1,"bad predecessor")
                exposed[x] = support[0]
        if exposed:
            require(len(exposed)==2,"wrong terminal width")
            terminals[j] = exposed
    return full,terminals


def normalized(short,full,local,rhs):
    def col(x):
        key,b = local[x]
        return (1<<(1+key))^b
    basis = {}
    for c,r in short.values():
        require(extend_binary(basis,[xor(col(i) for i in c)^r]),"binary conflict")
    for j,c in full.items():
        require(extend_binary(basis,[xor(col(i) for i in c)^rhs[j]]),"full conflict")
    memo = {}
    for j in sorted(basis):
        h = 1<<(j-1)
        a = h^basis[j]
        r = 0
        while a:
            bit = a&-a
            r ^= memo.get(bit,bit)
            a -= bit
        memo[h] = r
    return {x:memo.get(1<<(k+1),1<<(k+1))^b for x,(k,b) in local.items()}


class Unordered:
    def __init__(self,rows,rhs,mark):
        require(len(rhs)==len(rows) and set(rhs)<={0,1},"right side")
        self.rhs = rhs
        adj = incidence(rows).reshape(-1,3)
        self.checks = rows.data
        self.inc = adj.data
        short = zero_groups(rows,adj,rhs)
        self.local,sizes = components(short)
        full,self.terminals = terminal_candidates(rows,adj,short,self.local)
        self.normal = normalized(short,full,self.local,rhs)
        require(mark in self.normal,"no marked expression")
        self.marker = self.normal[mark]
        self.paths,self.big = paths_and_tails(full,self.local,sizes)

    def trace(self,k):
        """At a last row, follow both separate earlier rows back to the same z."""
        counts = {}
        forced = self.normal
        taken = bytearray(len(self.rhs))
        inc = self.inc
        checks = self.checks
        for last,ends in self.terminals.items():
            x,y = ends
            z = xor(three(checks,last))^x^y
            ports = x,y,z
            rx,ry = ends[x],ends[y]
            dx = dy = dz = 0
            sx = sy = sz = 0
            require(not(taken[x] or taken[y] or taken[z]),"reused terminal")
            taken[x]=taken[y]=taken[z]=1
            for step in range(k-1):
                a,b = set(three(checks,rx))-{x},set(three(checks,ry))-{y}
                z, = a&b
                x,y = xor(b)^z,xor(a)^z
                mid = xor(three(inc,z))^rx^ry
                require(set(three(checks,mid))=={x,y,z},"chain shape")
                dx ^= self.rhs[rx]^self.rhs[mid]
                dy ^= self.rhs[ry]^self.rhs[mid]
                dz = dx^dy^self.rhs[mid]^self.rhs[last]
                sx += dx
                sy += dy
                sz += dz
                require(not(taken[x] or taken[y] or taken[z]),"reused slot")
                taken[x]=taken[y]=taken[z]=1
                if step+2<k:
                    rx,ry = xor(three(inc,x))^mid^ry,xor(three(inc,y))^mid^rx
            require(x in forced and y in forced and forced[x]^forced[ports[0]]==dx
                    and forced[y]^forced[ports[1]]==dy,"chain ends")
            for v,h in zip(ports,(sx,sy,sz)):
                t = self.local[v][0]
                require(t in self.big and t not in counts,"repeated data component")
                counts[t] = (self.normal[v]^int(2*h>k),min(h,k-h))
        return counts


def small_tensor(table):
    abc = tuple(product(range(2),repeat=3))
    tensor = {(a,b,c):table[(16<<a)+(4<<b)+(1<<c)] for a,b,c in abc}
    if any(tensor[t]!=tensor[tuple(sorted(t))] for t in abc):
        return None
    for i,j,k in product(range(4),repeat=3):
        if xor(tensor[a,b,c] for a,b,c in abc if (i>>a)&(j>>b)&(k>>c)&1)!=table[16*i+4*j+k]:
            return None
    return tensor


def small_read(rows,rhs,mark,stats,*,orders_of=infer):
    """Fixed four-form comparison. Only the supplied matrix, address and marker enter."""
    try:
        physical = Unordered(rows,rhs,mark)
        stats.update(paths=sorted(sum(map(len,p)) for p in physical.paths),
                     data=len(physical.big),terminals=len(physical.terminals))
        require(len(rows)%136==0 and len(physical.big)==64,"not the small frame")
        candidates = orders_of(physical.paths,physical.big)
        k = len(rows)//68
        pool = physical.trace(k)
        minority = sum(cost for _,cost in pool.values())
        stats.update(orders=len(candidates),minority=minority)
        require(32*minority<=k*64 and len(pool)==48,"insufficient repetition")
    except (ValueError,IndexError,KeyError,Refusal):
        return None
    reject = set()
    stats["valid"] = 0
    for order in candidates:
        if set(order[16:])!=set(pool):
            continue
        t = small_tensor([0]*16+[pool[x][0] for x in order[16:]])
        if t is None:
            continue
        stats["valid"] += 1
        for b in range(2):
            if not gram_screen(pin_tests(t,physical.marker,b),3,{}):
                reject.add(b)
    if len(reject)==1:
        return 1-reject.pop()
    return None
