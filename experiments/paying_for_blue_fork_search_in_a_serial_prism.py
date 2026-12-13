"""Exact two-name draws from one viable core, or the decision alone.

The promise is the signed serial six-use print. The default constructor
tries two received routes. The decision alternative needs a correct bit.
"""

from collections import defaultdict
from itertools import product

from count_the_remaining_pools_of_a_six_use_prism_guard import ActiveFiber
from reading_a_single_viable_pair_in_an_unpadded_six_use_prism_guard import (
    SignedPaths, canonical, narrow, trial)
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import exact_pair
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard, require


def maximal(rows, names):
    """Greatest dual-Horn solution, with every unforced variable set."""
    if rows is None:
        return None
    users = defaultdict(list)
    missing = []
    force = []
    ready = []
    for j,row in enumerate(rows):
        positives = [x for x in row if x>0]
        negatives = [-x for x in row if x<0]
        require(len(negatives)<=1,"unresolved negative pair")
        for x in positives:
            users[x].append(j)
        missing.append(len(positives))
        force.append(negatives[0] if negatives else None)
        if not positives:
            ready.append(j)
    zero = set()
    while ready:
        v = force[ready.pop()]
        if v is None:
            return None
        if v in zero:
            continue
        zero.add(v)
        for j in users[v]:
            missing[j] -= 1
            if not missing[j]:
                ready.append(j)
    return {x:int(x not in zero) for x in names}


def extensions(rows, names):
    """Keep the maximal word in each live subtree. Split on the first difference."""
    names = tuple(sorted(names))
    best = maximal(rows,names)
    if best is None:
        return
    stack = [(0,best)]
    while stack:
        first,word = stack.pop()
        yield word
        # Any other word first differs by a 1 -> 0. Branch on its first
        # difference from this maximum, keeping all already decided sites.
        pin = {x:word[x] for x in names[:first]}
        for j in range(first,len(names)):
            x = names[j]
            if word[x]:
                pin[x] = 0
                alt = maximal(narrow(rows,pin),names[j+1:])
                if alt is not None:
                    stack.append((j+1,pin|alt))
            pin[x] = word[x]


class BlueSearch:
    """Project the pools. Pin one private bit, never a path identifier."""
    def __init__(self,p):
        self.p = p
        self.rows = narrow(p.rows,canonical(p,{}))
        require(self.rows is not None,"inconsistent rail pins")
        forks = [tail for tail in p.routes[0].values() if len(tail)==2]
        pairs = [frozenset(-x for x in c if x<0) for c in self.rows
                 if sum(x<0 for x in c)>1]
        require(len(forks)==len(set(forks))==len(pairs)
                and set(pairs)==set(forks),"unexpected blue forks")
        self.pins = tuple(sorted(min(t) for t in forks))
        require(len(set(self.pins))==len(forks),"shared private starts")
        self.free = p.core-set(self.pins)
        self.scans = 1<<len(self.pins)
        self.occurrences = len(p.core & p.routes[0].keys() & p.routes[1].keys())
        self.advance = self.scans << (1+self.occurrences//5)

    def masks(self):
        for values in product((0,1),repeat=len(self.pins)):
            yield dict(zip(self.pins,values,strict=True))

    def at(self,pin):
        require(pin.keys()==set(self.pins),"wrong pinned starts")
        for part in extensions(narrow(self.rows,pin),self.free):
            yield pin|part

    def groups(self):
        for pin in self.masks():
            yield from self.at(pin)


class PaidForks:
    """Charge empty subtrees to the first group.

    Without a witness, decision=True borrows a certified lower bound
    from the first group. Its mass is charged only once.
    """
    def __init__(self,rows,*,core=None,decision=None):
        require(core is None or decision is None,"choose one certificate")
        self.p = p = SignedPaths(rows)
        self.search = BlueSearch(p)
        self.first = None
        if decision is not None:
            require(type(decision) is bool,"need exact feasibility bit")
            self.credit = self.search.advance if decision else 0
            return
        if core is None:
            for side in (False,True):
                core = trial(p,side)
                if narrow(p.rows,canonical(p,core))==[]:
                    break
            else:
                raise ValueError("neither extremal path succeeded")
        require(core.keys()==p.core and set(core.values())<={0,1} and
                narrow(p.rows,canonical(p,core))==[],"invalid active core")
        self.first = dict(core)
        self.credit = ActiveFiber(p,self.first).mass
        require(self.credit>=self.search.advance,"outside serial charge")

    def late_weights(self):
        if not self.credit:
            return
        debit = self.credit if self.first is None else 0
        seen = False
        for word in self.search.groups():
            if word==self.first:
                assert not seen
                seen = True
                continue
            value = ActiveFiber(self.p,word).mass
            assert value>=self.search.advance
            if value>debit:
                yield value-debit
            debit = 0
        assert debit==0 and (self.first is None or seen)

    def floor_coin(self,rng):
        total = 3+self.credit
        if rng.randrange(total):
            return 1
        for weight in self.late_weights():
            total += weight
            if rng.randrange(total)<weight:
                return 1
        return 0


def zero_run(rng,size):
    """Exact 2**(-size), stopping at the first nonzero block."""
    while size>0:
        k = min(4096,size)
        if rng.getrandbits(k):
            return False
        size -= k
    return True


def repeated_dyadic(rng,num,width,copies):
    """All successes in copies trials at probability num / 2**width."""
    if num==1:
        return zero_run(rng,width*copies)
    block = max(1,4096//width)
    threshold = num**block
    while copies>=block:
        if rng.getrandbits(block*width)>=threshold:
            return False
        copies -= block
    return not copies or rng.getrandbits(copies*width)<num**copies


def powered_pair(floor_coin,rec,rng,num,width,copies):
    """The spin factor must equal (num / 2**width)**copies."""
    f = rec.fiber.logical_count
    d = rec.unit
    require(d>0 and f>0 and f & (f-1)==0,"invalid reference")
    lower = (num-1).bit_length()
    require(num>=1 and width>=lower and copies>0,"invalid power")
    t = (d & -d).bit_length()-1
    c = d>>t
    e = (width-lower)*copies+t+1-f.bit_length()
    require(e>=0,"proposal too warm")
    while True:
        if rng.randrange(c+1):
            bit = floor_coin(rng)
            break
        if not zero_run(rng,e) or floor_coin(rng):
            continue
        if not repeated_dyadic(rng,num,lower,copies):
            continue
        w = rec.fiber.uniform_logical(rng)
        gap = rec.law.energy(w)-rec.law.floor
        require(gap>=0,"negative thermal gap")
        if gap and repeated_dyadic(rng,num,width,copies*(gap-1)):
            site,sign = rec.fiber.probe
            bit = ((w>>site)&1)^sign
            break
    a = rng.getrandbits(1)
    return a,a^bit


def dyadic_pair(floor_coin,rec,rng):
    """Same accepted weights as exact_pair without a long rational gcd."""
    q = rec.law.q
    f = rec.fiber.logical_count
    d = rec.unit
    require(d>0 and f>0 and 0<q<1,"invalid cold reference")
    k = q.denominator.bit_length()-1
    t = (d & -d).bit_length()-1
    e = k-(q.numerator-1).bit_length()+t+1-f.bit_length()
    if e<0 or q.denominator & (q.denominator-1) or f & (f-1):
        return exact_pair(floor_coin,rec,rng)
    return powered_pair(floor_coin,rec,rng,q.numerator,k,1)


class PaidPair:
    """Takes the calibrated triple list, tap and heat through ReceivedJoin.

    With certify, the caller sees only the recovered signed clauses and
    must return an active core on their names, or a zero-error Boolean
    decision on the existence of an active word.
    """
    def __init__(self,rec,*,certify=None):
        self.rec = rec
        self.g = g = SignedGuard(rec,allow_rail_first=True)
        answer = None if certify is None else certify(g.clauses)
        if type(answer) is bool:
            self.rule = PaidForks(g.clauses,decision=answer)
        else:
            self.rule = PaidForks(g.clauses,core=answer)

    def draw(self,rng):
        return dyadic_pair(self.rule.floor_coin,self.rec,rng)

    def draw_registered(self,rng):
        """Original printed strength only, without expanding its power."""
        return powered_pair(self.rule.floor_coin,self.rec,rng,524643,27,2*self.rec.law.N+31)
