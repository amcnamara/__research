"""One image transposition in the last-to-first part of a numbered prism."""

from collections import Counter
from fractions import Fraction
from types import SimpleNamespace

from linear_positive_triples_on_a_programmable_prism import Program
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def require(test):
    if not test:
        raise ValueError("expected a single first-class image transposition")


def transpose(program, x, y):
    """Interchange the two images, not their outgoing arrows."""
    require(x!=y and min(x,y)>=0 and max(x,y)<program.m)
    p = list(program.successor)
    a,b = p.index(x),p.index(y)
    require(min(a,b)>=2*program.m)
    p[a],p[b] = y,x
    return Program(tuple(p),program.inverted)


class OneSix:
    """Recover the only precursor under the last-to-first promise."""
    def __init__(self,program):
        self.program = program
        n = program.m
        p = program.successor
        require(all(t//n==(j//n+1)%3 for j,t in enumerate(p)))
        cycles = program.cycles()
        require(Counter(map(len,cycles))==Counter({6:1,3:n-2}))
        turn, = (c for c in cycles if len(c)==6)
        self.pair = tuple(sorted(j for j in turn if j<n))
        self.original = a = transpose(program,*self.pair)
        require(a.advances(3))
        s = a.successor
        triples = tuple((i//3,(s[i]-n)//3,(s[s[i]]-2*n)//3) for i in range(n))
        self.record = SimpleNamespace(triples=triples,marker=int(not a.inverted),inverted=a.inverted)

    def accepts(self,selection):
        x,y = self.pair
        return (x in selection)==(y in selection)


class ReadOneSix(ReceivedJoin):
    """Use the original signed bundle elimination before quotient labelling.

    The labelled triples on the restored record require the additional
    equality of the two affected choices. This class exposes the program
    and preimage only. It does not call a three-cycle counting routine.
    """
    def _label(self,order,probe):
        h = self.shore
        m = len(h.clauses)
        v = 9*m
        spare = len(order)-3-3*v
        require(m%3==0 and spare>=0 and len(self.fiber.logical)==2+4*v)
        require(h.unit==(1<<v)*3**(spare+3))
        tab = [h.tables[j] for j in order]
        require(not any(t.roots for t in tab[:3]+tab[3+3*v:]))
        source = {}
        for i in range(v):
            a,b = tab[3+2*i:5+2*i]
            r, = a.roots
            require(b.roots==(r,) and r not in source)
            source[r] = i+1
        require(source.keys()==h.sign.keys())
        rows = [tuple(sorted(source[r] for r in a.roots)) for a in tab[3+2*v:3+3*v]]
        nxt = []
        for row in rows[2*v//3:]:
            u, = (u for u in row if u%3==1)
            nxt.append((u-1)//3)
        i,k = divmod(probe[0]-h.n,12)
        require(0<=i<len(order))
        t = h.tables[i]
        r, = t.roots
        inv, = {b^h.sign[r]^(w>>k&1)^probe[1]
                for (b,),words in t.words.items() for w in words}
        self.program = program = Program(tuple(nxt),bool(inv))
        require(source[r]==program.marker)
        require(rows==[tuple(sorted(row)) for row in program.circuit().clauses])
        self.edit = OneSix(program)
        self.unit = h.unit
        self.inverted = bool(inv)
        root = {x:y for y,x in source.items()}
        self.labels = tuple(h.groups[root[1+3*i]] for i in range(m))
        self.triples = self.edit.record.triples
        self.marker = self.edit.record.marker
        x,y = self.edit.pair
        require(self.labels[x]==self.labels[y] and len(set(self.labels))==m-1)

    def lift(self,selected,rng):
        sel = tuple(selected)
        require(self.edit.accepts(sel))
        return super().lift(sel,rng)


def midpoint(surviving_constants,N):
    """Rational XOR mean allowing the registered positive heat on both sides."""
    c = surviving_constants
    require(c in (0,1,2) and N>=2)
    return 1-Fraction(1,2*(c+1))-Fraction(1,1<<(N+3))
