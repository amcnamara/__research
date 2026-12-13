"""One cycle of paired edges, one of singleton destinations in that orientation.

A destination is named by the preceding flag. The right terminal of each
interval starts a path visiting EVERY flag in it. The last source can
request any unfilled gap adjacent to a real flag.
"""
from fractions import Fraction
from functools import cached_property

from one_cycle_of_paired_contacts_with_buffered_prism_flags import PathFormula, Route, ring


def interleave(t):
    return tuple(i for j in range(t) for i in (j,j+t))


def path(t):
    if t<1:
        raise ValueError("need a positive arm size")
    c = 4*t
    order = interleave(t)
    right = tuple(range(2*c,c-1,-2))
    left = tuple(c-2*i-j for i in order for j in (2,1))
    return right+left+tuple(c+2*i+1 for i in order)


def weights(t):
    """Indexed by (external coverage, left tip, right tip)."""
    if t<1:
        raise ValueError("empty arm")
    q = 1<<t
    b = 3*q-2*t-3
    return (((q+(q-1)*b,b),(q,1)),
            ((4*t+1+2*t*(q-1)+b*b,b),(3*q-3,1)))


def lengths(t,tip):
    return (2*t,) if tip else range(1,2*t)


def one_arm(t,h,e):
    """Number of V assignments for the positive W prefix h."""
    if h<t:
        return (1<<(h-1))*(2*(t-h) if e else 1)
    return 1<<max(0,2*t-h-2+e) if h<2*t-1 else 1


def arm_unrank(t,tip,e,rank):
    for h in lengths(t,tip):
        z = one_arm(t,h,e)
        if rank<z:
            break
        rank -= z
    else:
        raise IndexError("prefix index")
    yield from range(2,2*h+1,2)
    # The last V needs e, while its predecessor sees W or V.
    dp = [(1,e)]
    seq = interleave(t)
    for i in reversed(seq):
        no,yes = dp[-1]
        count = no+(yes if i>h else 0)
        dp.append((count,count if i<h else (yes if i>h else 0)))
    assert dp[-1]==(z,z) and h>=1
    before = 1
    for i in seq:
        dp.pop()
        zero = dp[-1][0] if not before or i<h else 0
        before = int(rank>=zero)
        if before:
            rank -= zero
            assert i>h
            yield 2*i+1
    assert not rank and before<=e


def unrank(t,e,left,right,rank):
    """All extensions of fixed tip bits and fixed coverage for the exit."""
    if not 0<=rank<weights(t)[e][left][right]:
        raise IndexError("terminal index")
    c = 4*t
    order = interleave(t)
    if not left and not right:
        # Center off. All W are zero and the 4t V bits form one weakly increasing list.
        mass = 1+4*t*e
        if rank<mass:
            seq = [c+d*(2*i+1) for d in (-1,1) for i in order]
            return set(seq[len(seq)-rank:])
        rank -= mass
    active = {c}
    q = 1<<t
    if not right:
        # Empty right prefix. The right V at index zero is blocked by the center.
        size = (q-1 if not left else 1)
        count = size*(2*t if e else 1)
        if rank<count:
            suffix,r = divmod(rank,size)
            active.update(c-i for i in arm_unrank(t,left,0,r))
            active.update(c+2*j+1 for j in order[len(order)-suffix:])
            return active
        rank -= count
    size = 1 if right else 3*q-2*t-3 if e else q-1
    l,r = divmod(rank,size)
    active.update(c-i for i in arm_unrank(t,left,1,l))
    active.update(c+i for i in arm_unrank(t,right,e,r))
    return active


def orbit(p):
    at,seen = 0,set()
    while at not in seen:
        seen.add(at)
        at = p[at]
    return at==0 and len(seen)==len(p)


class TwoCycles:
    def __init__(self,route,t):
        self.route,self.t = route,t
        segment = path(t)
        self.groups = [(i,) for i in range(len(route.next)) if i not in route.paired]
        self.groups.extend(route.conflicts)
        if not self.groups or self.groups[0]!=(0,):
            raise ValueError("mark the first singleton group")
        self.real,self.exits = {},{}
        self.tips = set()
        starts = []
        n = 0
        pi = {}
        for group in self.groups:
            for i in group:
                self.real[i] = n
                n += 1
            starts.append(n)
            self.tips.update((n,n+8*t))
            for i,j in zip(segment,segment[1:]):
                pi[n+i] = n+j
            n += 8*t+1
        self.n = n
        # Real requests use only gaps touching a real flag. Try the preceding
        # gap first for a unary request to 0, including the final return.
        live = set(self.real.values())
        offers = {}
        for i in sorted(set(range(n))-set(pi.values()),reverse=True):
            support = frozenset({i,(i+1)%n}&live)
            assert support
            offers.setdefault(support,[]).append(i)
        for k,v in offers.items():
            if k=={0}:
                v.reverse()
        for i,choices in enumerate(route.next):
            opts = offers.get(frozenset(self.real[j] for j in choices))
            if not opts:
                raise ValueError("real request cannot be placed")
            pi[self.real[i]] = opts.pop()
        # Every remaining chain ends at one interval exit. Close in the
        # increasing order of the initial vertices, including length-zero paths.
        heads = sorted(set(range(n))-set(pi.values()))
        assert len(heads)==len(starts)
        seen = set()
        for start,new in zip(heads,heads[1:]+heads[:1],strict=True):
            at = start
            while at in pi:
                assert at not in seen
                seen.add(at)
                at = pi[at]
            seen.add(at)
            self.exits[at-segment[-1]] = new
        if len(seen)!=n:
            raise ValueError("a cycle made solely of real requests")
        assert set(self.exits)==set(starts)
        pi.update({s+segment[-1]:v for s,v in self.exits.items()})
        self.perm = tuple(pi[i] for i in range(n))
        assert orbit(self.perm) and set(self.perm)==set(range(n))
        assert all(j!=i and (j+1)%n!=i for i,j in enumerate(self.perm))

    @cached_property
    def contacts(self):
        return ring(tuple((j+1)%self.n for j in self.perm))

    @property
    def clean_base(self):
        return weights(self.t)[0][0][0]**len(self.groups)

    @property
    def factor(self):
        w = weights(self.t)
        return Fraction(w[1][0][0],w[0][0][0])

    def bound(self):
        return Fraction(1<<(len(self.real)+6*len(self.groups)),1<<self.t)

    def clean_flags(self,chosen,index):
        if not self.route.accepts(chosen):
            raise ValueError("not a path")
        flags = {self.real[i] for i in chosen}
        for s,v in self.exits.items():
            e = int(v in flags or (v+1)%self.n in flags)
            index,d = divmod(index,weights(self.t)[e][0][0])
            flags.update(s+i for i in unrank(self.t,e,0,0,d))
        if index:
            raise IndexError("clean word rank")
        assert flags.isdisjoint(self.tips)
        return flags


def compiled(n,clauses,padding=1,slack=5):
    p = PathFormula(n,clauses,padding)
    r = len(p.route.next)
    g = r-len(p.route.conflicts)
    return p,TwoCycles(p.route,r+6*g+slack)


def toy(t,*,blocked=False):
    net = Route()
    a = net.flag()
    b,c = net.exclude(net.flag(),net.flag())
    net.step(a,b,c)
    net.step(b,c if blocked else a)
    net.step(c,b if blocked else a)
    return TwoCycles(net,t)
