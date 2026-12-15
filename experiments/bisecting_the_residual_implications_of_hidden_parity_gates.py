"""Solve the paired reading by halving a chain of implications.

A literal 2*j+b means that site j has value b. Site masks, pins and
word values use j as a bit position. No orientation or basis is given.
"""
from dataclasses import dataclass

from one_initial_affine_support_before_public_parity_search import AffineReader, raw, up


def literal(i,b):
    return 2*(i.bit_length()-1)+b


def site(l):
    return 1<<(l//2)


def opposite(m):
    return sum(1<<(i^1) for i in raw.bits(m))


def closure(arcs,units=0):
    # All edges include their contrapositives.
    vertices = units | opposite(units)
    for a,b in arcs:
        vertices |= (1<<a)|(1<<b)
    reach = {a:1<<a for a in raw.bits(vertices)}
    for a,b in arcs:
        reach[a] |= 1<<b
    for i in reach:
        for a in reach:
            if reach[a]>>i&1:
                reach[a] |= reach[i]
    return reach


def forced(reach,units):
    # Exact forced literals in the binary system with the given units.
    # None on inconsistency.
    out = 0
    for a,r in reach.items():
        if r>>(a^1)&1:
            out |= 1<<(a^1)
        if units>>a&1:
            out |= r
    if out & opposite(out):
        return None
    return out


def chain(reach,a,b):
    """One saturated chain from the class of a to the class of b."""
    path = []
    while True:
        down = reach[a]
        path.append(min(i for i in raw.bits(down) if reach[i]==down))
        if reach[b]==down:
            return tuple(path)
        a = max((i for i in raw.bits(down) if reach[i]!=down and reach[i]>>b&1),
                key=lambda i:reach[i].bit_count())


def requirements(gates,fixed,value):
    arcs = set()
    defaults = 0

    def arrow(p,q):
        arcs.add((p,q))
        arcs.add((q^1,p^1))

    for i,b,u,v,e in gates:
        if i&fixed:
            if bool(value&i)==b and not (u|v)&fixed:
                for a in (0,1):
                    arrow(literal(u,a),literal(v,a^e))
        elif not (u|v)&fixed:
            defaults |= 1<<literal(i,1-b)
        elif (u|v)&~fixed:
            t = (u|v)&~fixed
            arrow(literal(i,b),literal(t,e^int(bool((u|v)&value))))
    return arcs,defaults


@dataclass
class Node:
    answer: str
    fixed: int
    value: int
    ends: int = 0
    path: tuple = ()
    reach: dict | None = None
    origins: tuple = ()


class ImplicationSearch:
    def offers(self,s):
        for j in raw.bits(s.ends):
            yield 1<<j

    def node(self,fixed=0,value=0,audit=None):
        outcome = up(self.H,fixed,value)
        if outcome is None:
            return Node("NO",fixed,value)
        fixed,value = outcome
        arcs,owners = set(),{}
        units = 0
        for h,gates in self.gates.items():
            here,requests = requirements(gates,fixed,value)
            reach = closure(here,requests)
            if forced(reach,0) is None:
                return Node("NO",fixed,value)
            f = forced(reach,requests)
            if f is None:
                return Node("BLOCK",fixed,value,self.blocks[h]&~fixed,origins=(h,))
            units |= f
            for l in raw.bits(f):
                owners[l] = h
            dead = f|opposite(f)
            kept = {(a,b) for a,b in here if not (dead>>a | dead>>b)&1}
            arcs |= kept
            if audit is not None:
                audit(h,gates,fixed,value,kept,f)
        reach = closure(arcs,units)
        if forced(reach,0) is None:
            return Node("NO",fixed,value)
        for l in raw.bits(units):
            targets = reach[l]&opposite(units)
            if targets:
                t = (targets&-targets).bit_length()-1
                ends = self.blocks[owners[l]]|self.blocks[owners[t^1]]
                return Node("CHAIN",fixed,value,ends&~fixed,chain(reach,l,t),reach,
                            (owners[l],owners[t^1]))
        # Close the units and greedily complete the remaining binary system.
        selected = forced(reach,units)
        assert selected is not None
        denied = opposite(selected)
        for a,r in reach.items():
            if (selected|denied)>>a&1:
                continue
            assert not r&denied
            selected |= r
            denied |= opposite(r)
        assert not selected&denied
        for a in raw.bits(selected):
            if a&1:
                value |= site(a)
        assert all(value&m!=v for m,v in self.H)
        return Node("YES",(1<<self.n)-1,value)

    def trial(self,k,log=None,*,fixed=0,value=0):
        if log is None:
            log = {}
        k=min(k,self.n)
        if k<0:
            raise ValueError("negative budget")
        log.update(steps=0,local=0,chains=0,width=0,
                   calls=0,halves=0,longest=0,ends=0)
        def visit(fixed,value,left):
            s=self.node(fixed,value)
            log['steps']+=1
            if s.answer=='YES':
                return 'YES',s.value
            if s.answer=='NO':
                return 'NO',None
            log['local' if s.answer=='BLOCK' else 'chains']+=1
            log['width']=max(log['width'],len(s.path))
            log['ends']=max(log['ends'],s.ends.bit_count())
            if not left:
                return 'OPEN',None
            # If the path meets the hidden set, at most one side can be open.
            path=s.path
            fixed,value=s.fixed,s.value
            splits=0
            while path:
                m=len(path)//2
                l=path[m]
                i=site(l)
                splits+=1
                log['longest']=max(log['longest'],splits)
                log['calls']+=1
                unproved=[]
                for b in (0,1):
                    bit=(l&1)^(1-b)
                    if fixed&i and bool(value&i)!=bit:
                        continue
                    verdict,w=yield (fixed|i,value|i*bit,left-1)
                    if verdict=='YES':
                        return verdict,w
                    if verdict!='NO':
                        unproved.append((b,bit))
                if not unproved:
                    return 'NO',None
                if len(unproved)>1:
                    break
                b,bit=unproved[0]
                fixed,value=fixed|i,value|i*bit
                path=path[:m] if b else path[m+1:]
                log['halves']+=1
            for i in self.offers(s):
                assert i and not i&s.fixed
                if i.bit_count()>1:
                    log['pairs']=log.get('pairs',0)+1
                complete=True
                sub=0
                while True:
                    verdict,w=yield (s.fixed|i,s.value|sub,left-1)
                    if verdict=='YES':
                        return verdict,w
                    complete &= verdict=='NO'
                    if sub==i:
                        break
                    sub=(sub-i)&i
                if complete:
                    return 'NO',None
            return 'OPEN',None

        stack=[visit(fixed,value,k)]
        result=None
        while stack:
            try:
                query=stack[-1].send(result)
                stack.append(visit(*query))
                result=None
            except StopIteration as e:
                result=e.value
                stack.pop()
        return result


class ChainReader(ImplicationSearch,AffineReader):
    def __init__(self,n,H):
        super().__init__(n,H)
        if self.rank:
            raise ValueError("zero affine rank required")


def public(N,rows,k,d,logs=None):
    for r in raw.presentations(raw.recover(N,rows)):
        try:
            job=ChainReader(r.chart.n,raw.corner_list(r))
        except ValueError:
            continue
        if job.d>d:
            continue
        log={}
        ans,w=job.trial(k,log)
        if logs is not None:
            logs.append(log)
        if ans=='NO':
            return ans,None
        if ans=='YES':
            out=r.lift(w)
            assert not raw.values(rows,raw.point(N,out))
            return ans,out
    return 'OPEN',None
