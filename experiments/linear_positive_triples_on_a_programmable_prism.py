"""A parsimonious linear service compiler. Only the successor permutation varies at fixed size."""
from collections import defaultdict
from dataclasses import dataclass, replace
from itertools import combinations

from three_positive_uses_for_a_guarded_prism_marker import (
    default_word, literal, original_ground, three_use_marker, valid)
from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    GuardedExactOne, compile_exact_one_prism)


def linear(rows):
    seen = set()
    for row in rows:
        if len(row)!=3 or len(set(row))!=3:
            return False
        for pair in combinations(sorted(row),2):
            if pair in seen:
                return False
            seen.add(pair)
    return True


def rotated(parts):
    """Two fixed tag columns. The first column of the final part holds the program."""
    first,second,last = parts
    def row(i,j):
        return (last[3*i+j][0],last[3*i+(j+1)%3][2],last[3*i+(j-1)%3][1])
    return first,second,tuple(row(i,j) for i in range(len(last)//3) for j in range(3))


@dataclass(frozen=True)
class Program:
    successor: tuple
    inverted: bool = False

    def __post_init__(self):
        p = self.successor
        if not p or len(p)%3 or sorted(p)!=list(range(len(p))):
            raise ValueError("expected a permutation of all position slots")
        if any(i//3==j//3 for i,j in enumerate(p)):
            raise ValueError("a same-row successor can repeat a pair")
        if any((i%3==0)!=(j%3==0) for i,j in enumerate(p)):
            raise ValueError("the permutation moves a default-true slot to a false slot")

    @property
    def m(self):
        return len(self.successor)//3

    @property
    def marker(self):
        return 1 if self.inverted else 4

    @property
    def default(self):
        return sum(0b100010001<<(9*i) for i in range(self.m))

    def parts(self):
        first = tuple(tuple(9*i+3*j+t for j in range(3))
                      for i in range(self.m) for t in (1,2,3))
        second = tuple((3*i+1,3*i+2,3*i+3) for i in range(3*self.m))
        last = tuple((3*j+1,3*i+2,3*i+3) for i,j in enumerate(self.successor))
        return rotated((first,second,last))

    def circuit(self):
        layers = self.parts()
        g = GuardedExactOne(9*self.m,sum(layers,()),self.marker)
        for layer in layers:
            if sorted(x for row in layer for x in row)!=list(range(1,g.variables+1)):
                raise ArithmeticError("incomplete service partition")
        if not linear(g.clauses) or not valid(g,self.default):
            raise ArithmeticError("failed linearity or common default")
        return g

    def prism(self):
        job = compile_exact_one_prism(self.circuit())
        if self.inverted:
            site,offset = job.probe
            job = replace(job,probe=(site,offset^1))
        return job

    def ground(self,word,index=0):
        return original_ground(compile_exact_one_prism(self.circuit()),word,index)

    def cycles(self):
        seen,cycles = set(),[]
        for i in range(len(self.successor)):
            path = []
            while i not in seen:
                path.append(i)
                seen.add(i)
                i = self.successor[i]
            if path:
                cycles.append(tuple(path))
        return tuple(cycles)

    def advances(self,length):
        """Each cycle advances one equal row class, in a prescribed cyclic order."""
        if length<2 or self.m%length:
            return False
        size = 3*(self.m//length)
        return (all(len(c)==length for c in self.cycles()) and
                all(j//size==(i//size+1)%length for i,j in enumerate(self.successor)))


class Split:
    """Encode ordered triples with default 100 and tap in the first row."""
    def __init__(self,rows,inverted=False,by_color=False):
        self.rows = tuple(rows)
        occurrences = defaultdict(list)
        for i,row in enumerate(self.rows):
            for j,u in enumerate(row):
                occurrences[u].append(3*i+j)
        self.occurrences = dict(occurrences)
        p = [None]*(3*len(self.rows))
        for slots in self.occurrences.values():
            if not by_color:
                slots.sort(key=lambda i:(i%3,i))
            for i,j in zip(slots,slots[1:]+slots[:1],strict=True):
                p[i] = j
        self.program = Program(tuple(p),inverted)
        if by_color and not self.program.advances(3):
            raise ValueError("missing three service colors")

    def lift(self,word):
        result = 0
        for i,row in enumerate(self.rows):
            values = [literal(word,u) for u in row]
            if sum(values)!=1:
                raise ValueError("input violates an exact-one row")
            k = values.index(1)
            for t in range(3):
                result |= 1<<(9*i+3*((k+t)%3)+t)
        if not valid(self.program.circuit(),result):
            raise ArithmeticError("invalid cyclic tag assignment")
        return result

    def decode(self,word):
        if not valid(self.program.circuit(),word):
            raise ValueError("invalid service word")
        return sum(literal(word,1+3*seq[0])<<(u-1)
                   for u,seq in self.occurrences.items())


def sorted_row(row,word,marker):
    ordered = tuple(sorted(row,key=lambda x:(1-literal(word,x),x!=marker)))
    if tuple(literal(word,u) for u in ordered)!=(1,0,0):
        raise ValueError("bad default")
    return ordered


class LinearMarker:
    def __init__(self,source,*,folded=False,pad_to=None,triads=False):
        self.source = source
        b = source.old.marker
        self.initial = 1 if folded else default_word(source.old)
        default = self.rails(self.initial)
        rows = list(source.rows)
        if pad_to is not None:
            if pad_to<len(rows):
                raise ValueError("pad length is too short")
            rows.extend([rows[0]]*(pad_to-len(rows)))
        t = next(j for j,row in enumerate(rows) if b in row)
        rows[0],rows[t] = rows[t],rows[0]
        first = Split([sorted_row(row,default,b) for row in rows],folded)
        self.layers = [first]
        if triads:
            g = first.program
            rows = [sorted_row(row,g.default,g.marker) for part in g.parts() for row in part]
            self.layers.append(Split(rows,folded,by_color=True))
        self.program = self.layers[-1].program
        if self.lift(self.initial)!=self.program.default:
            raise ArithmeticError("wrong default")

    def rails(self,old):
        return old | sum((1-literal(old,x)) << (y-1)
                         for x,y in self.source.complement.items())

    def lift(self,old):
        if not valid(self.source.old,old):
            raise ValueError("invalid original assignment")
        word = self.rails(old)
        for splitter in self.layers:
            word = splitter.lift(word)
        return word

    def decode(self,word):
        port = literal(word,self.program.marker)
        for splitter in reversed(self.layers):
            word = splitter.decode(word)
        g = self.source.old
        old = word & ((1<<g.variables)-1)
        if word!=self.rails(old) or not valid(g,old) or literal(old,g.marker)!=port:
            raise ArithmeticError("failed original guard recovery")
        return old


def linear_marker(variables,cnf,padding,*,pad_to=None,triads=False):
    return LinearMarker(three_use_marker(variables,cnf,padding),pad_to=pad_to,triads=triads)
