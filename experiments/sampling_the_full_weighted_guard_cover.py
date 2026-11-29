"""Exact thermal sampling on the split registers of an indexed signed guard source."""

from dataclasses import dataclass
from decimal import Context, Decimal, MAX_EMAX, MIN_EMIN, ROUND_FLOOR
from fractions import Fraction
from functools import lru_cache
from math import prod

from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardInteractions


@dataclass(frozen=True)
class CoverCells:
    """Cell numbers in their recovered successor order, indexed by public names."""
    variables: tuple
    clauses: tuple
    count: int

    def emitted(self, site):
        n = len(self.variables)
        return self.variables[site//3] if site < 3*n else self.clauses[(site-3*n)//15]


def recover_cells(rows, n):
    """Recognize a cell cycle using the typed incidence lists, without orientation advice."""
    s, rem = divmod(n, 3)
    if rem or s < 2 or s % 2 or len(rows) % s:
        raise ValueError("expected three equal even variable fibers")
    batches = len(rows)//s
    if batches < 16 or batches % 8:
        raise ValueError("expected at least two complete corner sets")
    neighbors = [set() for _ in range(2*s)]
    for j in range(batches):
        used = [set() for _ in range(3)]
        for row in rows[j*s:(j+1)*s]:
            if len(row) != 3:
                raise ValueError("expected a proper typed triple")
            for i, lit in enumerate(row):
                x = abs(lit)-1
                if x//s != i or int(lit<0) != (j>>i)&1 or x in used[i]:
                    raise ValueError("invalid signed incidence permutation")
                used[i].add(x)
            a,b,_ = (abs(v)-1 for v in row)
            neighbors[a].add(b)
            neighbors[b].add(a)
    cell = [None]*n
    roots = []
    for a in range(s):
        if cell[a] is not None:
            continue
        bs = neighbors[a]
        aa = {u for b in bs for u in neighbors[b]}
        if (len(bs) != 2 or len(aa) != 2 or any(neighbors[u] != bs for u in aa)
                or any(neighbors[b] != aa for b in bs)):
            raise ValueError("first two fibers do not give disjoint four-site cells")
        c = len(roots)
        roots.append(a)
        for u in aa|bs:
            cell[u] = c
    clauses = tuple(cell[abs(a)-1] for a,_,_ in rows)
    for h,(_,_,lit) in enumerate(rows[:8*s]):
        u = abs(lit)-1
        if cell[u] not in (None,clauses[h]):
            raise ValueError("ambiguous third-fiber owner")
        cell[u] = clauses[h]
    nxt = {}
    for h,(_,_,lit) in enumerate(rows):
        a,c = clauses[h],cell[abs(lit)-1]
        if h//(8*s) == 1:
            if nxt.setdefault(a,c) != c:
                raise ValueError("multiple successor cells")
        elif a != c:
            raise ValueError("third contact leaves its cell")
    at, cycle = 0, []
    seen = set()
    while at not in seen:
        seen.add(at)
        cycle.append(at)
        at = nxt[at]
    if at != 0 or len(cycle) != len(roots):
        raise ValueError("the successor does not give one cycle")
    labels = {c:i for i,c in enumerate(cycle)}
    return CoverCells(tuple(labels[c] for c in cell),tuple(labels[c] for c in clauses),len(cycle))


@dataclass(frozen=True)
class Table:
    sites: tuple
    weights: tuple


def factor_graph(scopes):
    neighbors = {}
    for scope in scopes:
        for v in scope:
            neighbors.setdefault(v,set()).update(u for u in scope if u != v)
    return neighbors


def cell_boundary(graph, cells, order):
    """Maximum number of later binary sites with an original edge back across the cut."""
    if sorted(order) != list(range(cells.count)):
        raise ValueError("expected a permutation of all recovered cells")
    rank = {c:i for i,c in enumerate(order)}
    where = {v:rank[cells.emitted(v)] for v in graph}
    delta = [0]*(cells.count+1)
    loads = [0]*cells.count
    for v, adj in graph.items():
        j = where[v]
        loads[j] += 1
        start = min((where[u] for u in adj),default=j)
        if start < j:
            delta[start] += 1
            delta[j] -= 1
    b = current = 0
    for inc in delta:
        current += inc
        b = max(b,current)
    return b,max(loads)


def elimination_profile(graph, order):
    work = {v:set(adj) for v,adj in graph.items()}
    width = entries = 0
    for v in order:
        adj = work.pop(v)
        width = max(width,len(adj))
        entries += 1 << len(adj)
        for u in adj:
            work[u].discard(v)
            work[u].update(adj-{u})
    if work:
        raise ValueError("missing elimination variables")
    return width,entries


def cell_orders(count):
    normal = tuple(range(count))
    half = (count+1)//2
    folded = tuple(j for i in range(half) for j in (i,i+half) if j<count)
    return tuple(dict.fromkeys((normal,folded)))


def bit_index(sites, word):
    return sum(((word>>v)&1)<<i for i,v in enumerate(sites))


def scatter(sites, index):
    return sum(((index>>i)&1)<<v for i,v in enumerate(sites))


def weighted_index(weights, rng):
    r = rng.randrange(sum(weights))
    for i,w in enumerate(weights):
        if r < w:
            return i
        r -= w
    raise ArithmeticError("invalid integer mass table")


def packet_readings(factors):
    readings = [[] for _ in factors.source.packets]
    for v,p,i,sign,_ in factors.interactions():
        readings[p].append((v,i,sign))
    return tuple(map(tuple,readings))


def conditional_packet(contacts, weight, beta, word):
    return tuple(1 << (beta*weight*sum(((word>>v)&1) == (sign^(i==a))
                                      for v,i,sign in contacts)) for a in range(3))


@lru_cache(maxsize=256)
def integrated_packet(specification, weight, beta):
    return tuple(sum(conditional_packet(specification,weight,beta,x))
                 for x in range(1<<len(specification)))


# Eight private binary copies and four external binary copies per emitted old clause.
_PRIVATE = (0,1,2,3,4,6,9,12)
_EXTERNAL = (5,7,10,13)


@lru_cache(maxsize=64)
def clause_table(signatures):
    """Read the thirteen local tables in private-first, external-last coordinates."""
    indexed = [(tuple(bit_index(sites,x) for x in range(1<<12)),w) for sites,w in signatures]
    totals, conditionals = [], []
    for boundary in range(16):
        base = boundary<<8
        weights = tuple(prod(w[indices[base+x]] for indices,w in indexed) for x in range(256))
        totals.append(sum(weights))
        conditionals.append(weights)
    return tuple(totals),tuple(conditionals)


class NativeGuard:
    def __init__(self, rows, n, beta=256):
        if type(beta) is not int or beta<0:
            raise ValueError("expected a nonnegative integer inverse temperature")
        self.beta = beta
        self.parent = guarded_three_contact_source(rows,n)
        self.factors = f = GuardInteractions(self.parent)
        self.contacts = packet_readings(f)
        self.ceiling = len(rows) + sum(len(c)*w for c,w in zip(self.contacts,f.weights,strict=True))
        self.tables, self.local = [], []
        private_owner = {}
        for h in range(len(rows)):
            base = 3*n+15*h
            for offset in _PRIVATE:
                private_owner[base+offset] = h
        grouped = [[] for _ in rows]
        for contacts,w in zip(self.contacts,f.weights,strict=True):
            sites = tuple(v for v,_,_ in contacts)
            spec = tuple((j,i,sign) for j,(_,i,sign) in enumerate(contacts))
            table = Table(sites,integrated_packet(spec,w,beta))
            owners = {private_owner[v] for v in sites if v in private_owner}
            if owners:
                h, = owners
                grouped[h].append(table)
            else:
                self.tables.append(table)
        for h,tables in enumerate(grouped):
            base = 3*n+15*h
            private = tuple(base+i for i in _PRIVATE)
            external = tuple(base+i for i in _EXTERNAL)
            coord = {v:i for i,v in enumerate(private+external)}
            signature = tuple(sorted((tuple(coord[v] for v in tab.sites),tab.weights) for tab in tables))
            if len(signature) != 13:
                raise ArithmeticError("incomplete clause-private packet set")
            totals, conditionals = clause_table(signature)
            self.local.append((private,external,conditionals))
            self.tables.append(Table(external,totals))
        self.tables.extend(Table((v,),(1,1<<beta)) for v in f.clause_guards)
        self.graph = factor_graph(tab.sites for tab in self.tables)

    def order(self, cells=None):
        emission = tuple(sorted(self.graph))
        if cells is None:
            return emission
        candidates = [emission]
        for order in cell_orders(cells.count):
            rank = {c:i for i,c in enumerate(order)}
            candidates.append(tuple(sorted(emission,key=lambda v:rank[cells.emitted(v)])))
        return min(candidates,key=lambda seq:elimination_profile(self.graph,seq))

    def complete(self, outer, rng):
        word = outer
        for private,external,conditionals in self.local:
            word |= scatter(private,weighted_index(conditionals[bit_index(external,word)],rng))
        choices = tuple(weighted_index(conditional_packet(c,w,self.beta,word),rng)
                        for c,w in zip(self.contacts,self.factors.weights,strict=True))
        return word,choices

    def energy(self, word, choices):
        if len(choices)!=len(self.contacts) or any(x not in (0,1,2) for x in choices):
            raise ValueError("one ternary choice per packet required")
        if word < 0 or word & ~sum(1<<v for v in self.factors.source.shared):
            raise ValueError("invalid binary register word")
        return (sum(1-((word>>v)&1) for v in self.factors.clause_guards)
                + sum(w*sum(((word>>v)&1) != (sign^(a==i)) for v,i,sign in c)
                      for c,w,a in zip(self.contacts,self.factors.weights,choices,strict=True)))

    def atom_integer(self, word, choices):
        return 1 << (self.beta*(self.ceiling-self.energy(word,choices)))

    def matching(self, word, choices, decoder):
        """Restore the complete labeled perfect matching with the original indexed decoder."""
        from alternating_cycle_distance_for_dense_gibbs_checks import matching_for_word
        self.energy(word,choices)
        if decoder.parent != self.parent:
            raise ValueError("decoder uses a different signed print")
        repairs = decoder.repairs
        shared = set(self.factors.source.shared)
        for packet,a in zip(self.factors.source.packets,choices,strict=True):
            for i,(v,sign) in enumerate(packet):
                if v not in shared:
                    word |= (sign^(a==i))<<v
        split = repairs.split.equal_extension(repairs.printed.lift(word))
        for packet,ports,a in zip(self.factors.source.packets,repairs.logical,choices,strict=True):
            for i,((_,sign),port) in enumerate(zip(packet,ports,strict=True)):
                split ^= (((split>>port)&1)^sign^(a==i))<<port
        matching = matching_for_word(repairs.graph,split)
        if matching is None or repairs.graph.old_word(matching)!=split:
            raise ArithmeticError("full register word failed labeled matching reconstruction")
        return matching


def decimal_parts(value):
    """Extract the integer mantissa and exponent of a nonnegative rounded integer."""
    parts = value.as_tuple()
    return int(Decimal((0,parts.digits,0))),parts.exponent


def projected_indices(positions, length):
    delta = {bit:1<<j for j,bit in enumerate(positions)}
    indices = [0]
    for bit in range(length):
        step = delta.get(bit,0)
        indices += [x+step for x in indices] if step else indices[:]
    return indices


@dataclass(frozen=True)
class Conditional:
    site: int
    factors: tuple

    def masses(self, word, multiply, one):
        masses = [one,one]
        for tab in self.factors:
            i = bit_index(tab.sites,word)
            jump = 1<<tab.sites.index(self.site)
            masses[0] = multiply(masses[0],tab.weights[i])
            masses[1] = multiply(masses[1],tab.weights[i+jump])
        return masses


class Elimination:
    """Integer sums, or downward-rounded positive sums with a global relative enclosure."""

    def __init__(self, tables, order, digits=None):
        from operator import add,mul
        self.steps = []
        self.digits = digits
        if digits is None:
            plus,multiply,convert,one = add,mul,int,1
            self.envelope = (1,1)
        else:
            h = 10**(digits-1)
            errors = 8*(len(tables)+len(order)+1)
            if errors >= h:
                raise ValueError("insufficient working digits for positive contraction")
            self.envelope = (h,h-errors)
            ctx = Context(prec=digits,Emin=MIN_EMIN,Emax=MAX_EMAX,rounding=ROUND_FLOOR)
            plus,multiply,convert,one = ctx.add,ctx.multiply,ctx.create_decimal,Decimal(1)
        self.one,self.multiply = one,multiply
        rank = {v:i for i,v in enumerate(order)}
        buckets = [[] for _ in range(len(order)+1)]
        def put(tab):
            j = min((rank[v] for v in tab.sites),default=len(order))
            buckets[j].append(tab)
        for tab in tables:
            put(tab if digits is None else Table(tab.sites,tuple(map(convert,tab.weights))))
        for j,v in enumerate(order):
            incident = tuple(buckets[j])
            self.steps.append(Conditional(v,incident))
            others = sorted({u for tab in incident for u in tab.sites if u != v},key=rank.get)
            positions = {u:i for i,u in enumerate(others)}
            size = 1<<len(others)
            low = [one]*size
            high = [one]*size
            for tab in incident:
                # project the later coordinates, keeping the eliminated bit as a zero slot
                shift = tab.sites.index(v)
                back = tuple(positions[u] for u in tab.sites if u != v)
                idx = projected_indices(back,len(others))
                jump = 1<<shift
                mask = jump-1
                idx = [(x&mask)+((x&~mask)<<1) for x in idx]
                low = [multiply(a,tab.weights[k]) for a,k in zip(low,idx,strict=True)]
                high = [multiply(a,tab.weights[k+jump]) for a,k in zip(high,idx,strict=True)]
            put(Table(tuple(others),tuple(map(plus,low,high))))
        mass = one
        for tab in buckets[-1]:
            mass = multiply(mass,tab.weights[0])
        if digits is None:
            self.integer_lower = mass
        else:
            mantissa,exponent = decimal_parts(mass)
            self.integer_lower = mantissa*10**exponent

    def integer_bounds(self):
        h,d = self.envelope
        return self.integer_lower,self.integer_lower*h//d


class GuardSampler:
    """Draw all shared binary and packet ternary registers, and price complete positive atoms."""

    def __init__(self, native, cells=None, *, digits=28, order=None):
        self.native = native
        self.order = native.order(cells) if order is None else tuple(order)
        if len(self.order) != len(native.graph) or set(self.order) != set(native.graph):
            raise ValueError("expected every external binary register once")
        self.digits = digits
        if digits is not None:
            self.digits = max(digits,len(str(8*(len(native.tables)+len(self.order)+1)))+2)
        self.exact_digits = (native.beta*native.ceiling + len(native.factors.source.shared)
                             + 2*len(native.contacts) + 2)
        self.plans = {}

    def contract(self, digits):
        if digits not in self.plans:
            self.plans[digits] = Elimination(self.native.tables,self.order,digits)
        return self.plans[digits]

    def partition(self):
        return Fraction(self.contract(None).integer_lower,1<<(self.native.beta*self.native.ceiling))

    def score(self, word, choices):
        return Fraction(self.native.atom_integer(word,choices),self.contract(None).integer_lower)

    def score_bounds(self, word, choices, digits):
        lo,hi = self.contract(digits).integer_bounds()
        a = self.native.atom_integer(word,choices)
        return Fraction(a,hi),Fraction(a,lo)

    def draw(self, rng):
        original = self.contract(self.digits)
        word = 0
        for j in range(len(self.order)-1,-1,-1):
            plan = original
            prefix = bits = 0
            while True:
                b,a = plan.steps[j].masses(word,plan.multiply,plan.one)
                if plan.digits is None:
                    threshold = (a<<bits)-prefix*(a+b)
                    keep = threshold>0 and (threshold>=a+b or rng.randrange(a+b)<threshold)
                    break
                a,ea = decimal_parts(a)
                b,eb = decimal_parts(b)
                common = min(ea,eb)
                a *= 10**(ea-common)
                b *= 10**(eb-common)
                h,d = plan.envelope
                more = max(32, bits)
                prefix = (prefix<<more)+rng.getrandbits(more)
                bits += more
                if (prefix+1)*(d*a+h*b) <= (d*a)<<bits:
                    keep = True
                    break
                if prefix*(h*a+d*b) >= (h*a)<<bits:
                    keep = False
                    break
                finer = 2*plan.digits
                plan = self.contract(finer if finer<self.exact_digits else None)
            word |= int(keep)<<self.order[j]
        return self.native.complete(word,rng)
