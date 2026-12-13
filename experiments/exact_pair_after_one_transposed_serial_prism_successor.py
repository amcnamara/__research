"""One coalesced cycle on a serial guard, with a post-edit nonconstant decision.

ReadOneSix recovers the old program and the pair of identified first-class
slots. The two-name reader never needs to sample a whole accepting word.
"""

from collections import defaultdict
from copy import copy
from itertools import product

from paying_for_blue_fork_search_in_a_serial_prism import (
    ActiveFiber, BlueSearch, SignedGuard, SignedPaths, canonical, dyadic_pair,
    extensions, maximal, narrow, powered_pair, require)
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import propagate


class ActivatedSignals:
    """Remove fixed wires and primary rails before grouping guard internals."""

    def __init__(self,g):
        self.g = g
        self.fixed,rows = g.propagate(1)
        self.axis = {x:(i,0) for i,x in enumerate(g.primary,1)}
        for row in g.rows:
            if g.zero not in row or len(set(row))!=3:
                continue
            for x in row:
                if x in self.axis and not self.axis[x][1]:
                    y, = set(row)-{g.zero,x}
                    require(self.axis.setdefault(y,(self.axis[x][0],1))==(self.axis[x][0],1),
                            "inconsistent input rail")
        self.at = defaultdict(list)
        for row in rows:
            for x in row:
                self.at[x].append(row)

    def local(self,x):
        """A partial truth table on at most three real primary names."""
        if x in self.fixed:
            return (), {():self.fixed[x]}
        if x in self.axis:
            i,a = self.axis[x]
            return (i,), {(0,):a,(1,):1-a}
        region = set()
        work = [x]
        boundary = set()
        while work:
            u = work.pop()
            if u in self.axis:
                boundary.add(u)
                continue
            for row in self.at[u]:
                if row not in region:
                    region.add(row)
                    work.extend(row)
        support = tuple(sorted({self.axis[y][0] for y in boundary}))
        require(len(support)<=3,"not a single accepted clause")
        table = {}
        for values in product(range(2),repeat=len(support)):
            bits = dict(zip(support,values,strict=True))
            given = {y:bits[self.axis[y][0]]^self.axis[y][1] for y in boundary}
            result = propagate(region,given)
            if result is not None:
                pins,rest = result
                require(x in pins and not rest,"unfinished local gate")
                table[values] = pins[x]
        return support,table

    def equality(self,record,pair):
        def variable(i):
            x,y,_ = record.triples[i]
            return self.g.rows[x//3][(y-x)%3]
        tests = [self.local(variable(i)) for i in pair]
        coords = tuple(sorted({v for support,_ in tests for v in support}))
        require(len(coords)<=6,"too many exposed coordinates")
        for values in product(range(2),repeat=len(coords)):
            pin = dict(zip(coords,values,strict=True))
            a,b = (table.get(tuple(pin[v] for v in support)) for support,table in tests)
            if a is not None and a==b:
                yield pin


class RestrictedCells:
    """Disjoint descriptions by induced local values, then by blue masks."""

    def __init__(self,p,patterns):
        self.p = p
        self.search = s = BlueSearch(p)
        # At most six closed neighborhoods of size six and two lock bits.
        self.advance = max(1,s.advance>>38)
        self.constants = sum(any(all(x==v for x in pat.values()) for pat in patterns)
                             for v in (0,1))
        pools = set().union(*p.pools)
        locks = [dict(zip(p.prefix,bits,strict=True))
                 for bits in p.prefixes() if bits[:2]==(1,0)]
        self.cells = []
        require(len(locks)==4,"unexpected serial lock")
        for pin in patterns:
            require(len(pin)<=6 and pin.keys()<=p.names,"bad local assignment")
            accepted = [a for a in locks if all(a.get(x,b)==b for x,b in pin.items())]
            if not accepted:
                continue
            bg = canonical(p,{}) | accepted[0]
            if any(bg[x]!=b for x,b in pin.items() if x in bg and x not in pools):
                continue
            inside = {x:b for x,b in pin.items() if x in pools}
            # Leave every untested pool site ordinary. Projection onto V
            # is exact by deleting switches at all those sites.
            rows = narrow(p.rows,bg|inside)
            if rows is None:
                continue
            rows += [(x if b else -x,) for x,b in pin.items() if x in p.core]
            require(all(abs(x) in p.core for row in rows for x in row),"foreign variable")
            require(all(sum(x<0 and -x in s.free for x in row)<=1 for row in rows),
                    "blue mask did not resolve the negative pairs")
            conditioned = copy(p)
            conditioned.rows = (*p.rows,*((x if b else -x,) for x,b in inside.items()))
            self.cells.append((rows,conditioned,len(accepted),pin))

    def mass(self,i,core):
        _,p,choices,_ = self.cells[i]
        f = ActiveFiber(p,core)
        require(f.mass%4==0,"unequal lock copies")
        z = f.mass//4*choices
        require(z>=self.advance,"violated pin debit")
        return z

    def groups(self):
        s = self.search
        for i,(rows,_,_,_) in enumerate(self.cells):
            for bits in s.masks():
                for direct in extensions(narrow(rows,bits),s.free):
                    yield i,bits|direct

    def acquire(self):
        """Cheap certificate. Try both uniform blue starts under each admissible pin pattern."""
        s = self.search
        for i,(rows,_,_,_) in enumerate(self.cells):
            for b in (0,1):
                pin = dict.fromkeys(s.pins,b)
                result = maximal(narrow(rows,pin),s.free)
                if result is not None:
                    return i,pin|result
        return None


class MergedMarker:
    """Promise: an ordered last-to-first edit of a serial guard.

    Nonconstant viability refers to the edited primary relation. Supplying
    a wrong Boolean answer violates the contract. Without an answer,
    only use a validated successful trial, or the empty local list.
    """
    def __init__(self,rec,*,decision=None):
        self.rec = rec
        old = rec.edit.record
        self.g = SignedGuard(old,allow_rail_first=True)
        self.p = SignedPaths(self.g.clauses)
        signals = ActivatedSignals(self.g)
        self.patterns = tuple(signals.equality(old,rec.edit.pair))
        self.rule = RestrictedCells(self.p,self.patterns)
        self.first = None
        if decision is None and self.rule.cells:
            self.first = self.rule.acquire()
            require(self.first is not None,"unknown viability after merge")
            self.credit = self.rule.mass(*self.first)
        elif decision is None or decision is False:
            self.credit = 0
        else:
            require(decision is True,"need a Boolean decision")
            self.credit = self.rule.advance

    def late_weights(self):
        if not self.credit:
            return
        # A known cell is paid in full. A decision advances part of the
        # first live cell, regardless of its position in the scan.
        seen = self.first is None
        debt = self.credit if seen else 0
        for i,core in self.rule.groups():
            if self.first==(i,core):
                require(not seen,"duplicate initial group")
                seen = True
                continue
            w = self.rule.mass(i,core)
            if w>debt:
                yield w-debt
            debt = 0
        require(seen and not debt,"invalid survival certificate")

    def floor_coin(self,rng):
        count = 1+self.rule.constants+self.credit
        if rng.randrange(count):
            return 1
        for weight in self.late_weights():
            count += weight
            if rng.randrange(count)<weight:
                return 1
        return 0

    def draw(self,rng):
        return dyadic_pair(self.floor_coin,self.rec,rng)

    def draw_registered(self,rng):
        """Use the edited physical fiber, including on positive-gap proposals."""
        return powered_pair(self.floor_coin,self.rec,rng,524643,27,2*self.rec.law.N+31)
