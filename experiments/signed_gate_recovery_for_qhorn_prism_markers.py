"""Recover a parsimonious signed CNF from two measured splits and draw its q-Horn marker."""

from collections import Counter
from itertools import combinations

from quadratic_horn_weights_on_signed_pivot_clauses import literal_weight,pair_orientation,qhorn_word
from reading_the_guarded_split_twice_at_the_numbered_prism_marker import GuardedPair,InnerSplit,propagate


def require(ok,why):
    if not ok:
        raise ValueError(why)


def only(items):
    x, = items
    return x


class SignedGuard(InnerSplit):
    """Recover the signed marked branch of the genuine, nonfolded guard.

    Primary ID j denotes the bit chosen from the j-th input guard.
    Its first-stage cycle name is primary[j-1]. Free padding bits remain explicit primary choices.
    """

    def __init__(self,rec,*,allow_rail_first=False):
        super().__init__(rec.triples,rec.marker,rec.inverted)
        require(len(self.rows)>=4 and (allow_rail_first or not self.inverted),
                "expected an unfolded guard")
        rows = tuple(tuple(sorted(r)) for r in self.rows)
        mark = self.mark
        zero = self.zero = only(x for x,k in Counter(rows[1]).items() if k==2)
        const = only(set(rows[1])-{zero})
        require(mark not in (zero,const) and len(set(rows[0]))==3,"invalid marker")
        end = rows.index(rows[1],2)
        # Optional comparator with the ordinary marker's rail equation moved
        # to the front. Keep the physical slot order for propagation and lifts.
        self.rail_first = allow_rail_first and end+1<len(rows) and rows[end+1]!=rows[0]
        if self.rail_first:
            require(self.rows[0][2]==zero,"wrong front rail order")
            mark = self.rows[0][1]
            j = rows.index(rows[end+1],end+2)
            rows = list(rows)
            rows[j],rows[0] = rows[0],rows[j]
        require(not self.inverted or self.rail_first,"expected a tapped rail")
        require(end+1<len(rows) and rows[end+1]==rows[0],"missing displaced final duplicate")

        # Unordered literal pairs, apart from the distinguished zero rail.
        mate = {zero:const,const:zero}
        padding = False
        for row in rows[end+2:]:
            if row==rows[1]:
                padding = True
                continue
            require(not padding and zero in row and len(set(row))==3,"invalid rail row")
            x,y = (v for v in row if v!=zero)
            require(x not in mate and y not in mate,"overlapping rails")
            mate[x],mate[y] = y,x

        runs = []
        i = 2
        while i+5<=end and rows[i+4]!=rows[i+5]:
            a,b,c = rows[i],rows[i+2],rows[i+4]
            require(rows[i+1]==a and rows[i+3]==b and
                    all(len(set(row))==3 for row in (a,b,c)),"bad gate pattern")
            runs.append((set(a),set(b),set(c)))
            i+=5
        require((end-i)%2==0,"odd guard suffix")
        freq = Counter(x for row in rows for x in row)
        self.primary = []
        used = {mark,zero,const}
        opp = mate.get(mark)
        if opp is not None:
            used.add(opp)
        require((opp is None)==(i==end),"wrong marker complement")
        self.isolated = []
        for j in range(i,end,2):
            row = rows[j]
            require(rows[j+1]==row and opp in row and len(set(row))==3,"bad input guard")
            a,b = sorted((x for x in row if x!=opp),key=lambda x:(-freq[x],x))
            require(freq[b]==2 and a not in used and b not in used,"bad input slack")
            if freq[a]==2:
                self.isolated.append(len(self.primary)+1)
            used.update((a,b))
            self.primary.append(a)
        self.primary = tuple(self.primary)
        self.n = len(self.primary)
        self.isolated = tuple(self.isolated)

        # Orient each rail pair by the input guard or the producing gate.
        signal = {}
        def register(x):
            require(x not in signal,"repeated definition")
            signal[x] = x
            if x in mate:
                require(mate[x] not in used,"opposite rail reused")
                used.add(mate[x])
                signal[mate[x]] = -x
        for x in self.primary:
            register(x)

        self.gates = {}
        for a,b,c in runs:
            q = only(a&c)
            o = only(b&c)
            x = only(a&signal.keys())
            require(mate.get(x) in b,"gate inputs are not opposite")
            nb = only(c-{q,o})
            require(nb in signal,"missing second input")
            p = only(a-{x,q})
            r = only(b-{mate[x],o})
            new = {p,q,r,o}
            require(len(new)==4 and not new&used and
                    not {p,q,r}&mate.keys(),"nonprivate gate definition")
            used.update(new)
            self.gates[o] = (signal[x],-signal[nb])
            register(o)

        # The final row is E(marker, private, NOT value).
        signal.update({zero:zero,const:-zero})
        target = only(set(rows[0])&signal.keys())
        self.value = -signal[target]
        last = only(set(rows[0])-{mark,target})
        require(last not in used and last not in mate,"bad final slack")
        used.add(last)
        require(used==self.names,"unclassified cycles")
        self.clauses = self.flatten()

    def flatten(self):
        """Read the output conjunction and its negated conjunction children."""
        positions = {x:j for j,x in enumerate(self.primary,1)}
        def literal(l):
            j = positions[abs(l)]
            return j if l>0 else -j
        results = []
        pending = [self.value]
        visited = set()

        def consume(o):
            require(o not in visited,"gate has two live parents")
            visited.add(o)
            return self.gates[o]

        while pending:
            x = pending.pop()
            if abs(x)==self.zero:
                if x>0:
                    results.append(())
            elif x in self.gates:
                a,b = consume(x)
                pending.extend((b,a))
            elif -x in self.gates:
                stack = [-x]
                clause = set()
                while stack:
                    y = stack.pop()
                    if y in self.gates:
                        stack.extend(consume(y))
                    else:
                        require(abs(y) in positions,"nested negated conjunction")
                        clause.add(literal(-y))
                if not any(-y in clause for y in clause):
                    results.append(tuple(sorted(clause,key=abs)))
            else:
                require(abs(x) in positions,"unmapped output")
                results.append((literal(x),))
        return tuple(results)

    def complete(self,bits):
        """Lift an entire accepted primary word, including unused inputs."""
        require(len(bits)==self.n and all(v in (0,1) for v in bits),"wrong primary word")
        out = propagate(self.rows,dict(zip(self.primary,bits,strict=True))|{self.mark:1^self.inverted})
        require(out is not None,"rejected word")
        pins,left = out
        require(not left and pins.keys()==self.names,"nonunique gate completion")
        return {x for x,b in pins.items() if b}


def chart(n,clauses):
    """Use the ternary implementation on all pairs, then price every full clause."""
    pairs = [(j,) for j in range(1,n+1)]
    pairs.extend(pair for row in clauses for pair in combinations(row,2))
    weights,omitted = pair_orientation(pairs)
    if omitted:
        raise ArithmeticError("pairwise restrictions lost")
    if any(sum(literal_weight(x,weights) for x in row)>2 for row in clauses):
        raise ValueError("the recovered formula is outside q-Horn")
    return weights


class SignedExtension:
    """One chart, repeated prefix tests, no calls to a source CNF oracle."""

    def __init__(self,g):
        self.g = g
        self.weights = chart(g.n,g.clauses)

    def extension(self,prefix=()):
        require(len(prefix)<=self.g.n and all(b in (0,1) for b in prefix),"bad prefix")
        pins = tuple((i if b else -i,) for i,b in enumerate(prefix,1))
        word = qhorn_word(self.g.clauses+pins,self.weights)
        if word is not None:
            return tuple(word[i] for i in range(1,self.g.n+1))

    def inputs(self):
        stack = [()]
        while stack:
            prefix = stack.pop()
            if self.extension(prefix) is not None:
                if len(prefix)==self.g.n:
                    yield prefix
                else:
                    stack.extend((prefix+(1,),prefix+(0,)))

    def words(self):
        for bits in self.inputs():
            yield self.g.complete(bits)


class QHornPair(GuardedPair):
    """Reuse the exact first-replacement and thermal race on the acquired chart."""

    def __init__(self,rec):
        self.rec = rec
        self.g = SignedGuard(rec)
        closed = self.g.propagate(0)
        require(closed is not None and not closed[1] and closed[0].keys()==self.g.names,
                "uncertified default")
        require({v for v,b in closed[0].items() if b}==self.g.default,"wrong default")
        self.other = SignedExtension(self.g)


def read_floor_primaries(rec,g,raw):
    """From a canonical exterior word in rec.fiber's convention, recover primary bits.

    Require the marked floor. An untrusted sampler may also fail every check.
    """
    ref = rec.fiber
    require(0<=raw and raw.bit_length()<=ref.ref.sites,"bad exterior length")
    data = raw.to_bytes((ref.ref.sites+7)//8,"little")

    def bit(j):
        return (data[j//8]>>(j%8))&1
    for group in (*ref.pairs.values(),ref.internal):
        require(all((bit(a)^bit(b))==z for a,b,z in group),"wrong measurement")
    spins = bytearray((ref.n+7)//8)
    for i,sites in enumerate(ref.bundles):
        value = (sum(map(bit,sites))%2)^ref.gauge[i]
        spins[i//8] |= value<<(i%8)
    w = int.from_bytes(spins,"little")
    require(rec.law.energy(w)==rec.law.floor,"above minimum energy")
    h = rec.shore
    require((w&((1<<h.n)-1))==h.old,"wrong calibrated shore")
    values = {}
    for j,t in enumerate(h.tables):
        interior = (w>>(h.n+12*j))&4095
        key = only(k for k,options in t.words.items() if interior in options)
        for r,x in zip(t.roots,key,strict=True):
            y = x^h.sign[r]
            require(values.setdefault(r,y)==y,"inconsistent source")
    groups = {}
    for r,label in h.groups.items():
        v = values[r]
        require(groups.setdefault(label,v)==v,"inconsistent equality circuit")
    selected = {j for j,label in enumerate(rec.labels) if groups[label]}
    require((rec.marker in selected)^bool(rec.inverted),"unmarked word")
    bits = []
    for x in g.primary:
        slot = g.cycles[x-1][0]
        bits.append(int(g.edges[slot//3*3,slot] in selected))
    lifted = set(g.lift(g.complete(bits)))
    require(lifted==selected,"primary bits fail to lift")
    return tuple(bits)
