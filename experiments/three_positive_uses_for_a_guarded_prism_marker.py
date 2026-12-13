"""Three positive service uses per bit, with a constant factor for each original row."""
from collections import Counter, defaultdict
from math import prod

import networkx as nx

from conditioned_cyclic_planar_sat_spin_words import edge_options

from two_unmeasured_sat_names_in_a_parsimonious_prism import (
    GuardedExactOne, compile_exact_one_prism, guarded_exact_one,
)


def literal(word, x):
    return ((word >> (abs(x)-1)) & 1) ^ int(x < 0)


def valid(circuit, word):
    return 0 <= word < 1 << circuit.variables and all(
        sum(literal(word,x) for x in row) == 1 for row in circuit.clauses)


def default_word(old):
    """Propagate on the old guarded gate list. No branch or SAT oracle is used."""
    values = {j:0 for j in range(1,old.marker+2)}
    while len(values) < old.variables:
        before = len(values)
        for row in old.clauses:
            pending = [x for x in row if abs(x) not in values]
            if not pending:
                continue
            ones = sum(values[abs(x)] ^ int(x<0) for x in row if abs(x) in values)
            if ones or len(pending) == 1:
                for x in pending:
                    values[abs(x)] = int(not ones) ^ int(x<0)
        if len(values) == before:
            raise ValueError("default guard propagation stalled")
    word = sum(bit << (j-1) for j,bit in values.items())
    if not valid(old,word):
        raise ValueError("ordinary default assignment failed")
    return word


class ThreePositiveUses:
    """The entry takes the guarded circuit before service and marker ports are allocated."""

    def __init__(self,old):
        self.old = old
        zero = old.marker+1
        if old.clauses[0] != (zero,zero,-zero):
            raise ValueError("missing guarded constant definition")
        if {abs(x) for row in old.clauses for x in row} != set(range(1,old.variables+1)):
            raise ValueError("missing original variable or unsupported guest name")
        negatives = sorted({-x for row in old.clauses for x in row if x < 0})
        self.complement = {x:old.variables+i+1 for i,x in enumerate(negatives)}
        rows = [tuple(self.complement[-x] if x < 0 else x for x in row)
                for row in old.clauses]
        rows.extend((x,t,zero) for x,t in self.complement.items() if x != zero)
        self.split(rows,True)

    @classmethod
    def positive(cls,old):
        """Allow prior constant folding with an explicitly retained readout variable."""
        if (any(len(row)!=3 or min(row)<1 for row in old.clauses) or
            {x for row in old.clauses for x in row} != set(range(1,old.variables+1))):
            raise ValueError("expected positive rows and no absent variable")
        obj = cls.__new__(cls)
        obj.old,obj.complement = old,{}
        obj.split(old.clauses,False)
        return obj

    def split(self,rows,repeat_constant):
        old = self.old
        degrees = Counter(x for row in rows for x in row)
        # Repeating the constant row additionally keeps the two compact controls the same size.
        self.rows = tuple(row for i,row in enumerate(rows)
                          for _ in range(1+int((i==0 and repeat_constant) or
                                               any(degrees[x]==1 for x in row))))
        self.m = m = len(self.rows)
        copies = defaultdict(list)
        color = [[],[],[]]
        for j,row in enumerate(self.rows):
            for t in range(3):
                color[0].append(tuple(9*j+1+3*k+t for k in range(3)))
            for k,x in enumerate(row):
                z = 9*j+1+3*k
                copies[x].append(z)
                color[1].append((z,z+1,z+2))
        for same in copies.values():
            assert len(same) >= 2
            for z,following in zip(same,same[1:]+same[:1],strict=True):
                color[2].append((following,z+1,z+2))
        self.names = tuple(copies[x][0] for x in range(1,old.variables+1))
        self.parts = tuple(tuple(part) for part in color)
        self.circuit = GuardedExactOne(9*m,sum(self.parts,()),self.names[old.marker-1])
        assert all(sorted(x for row in part for x in row) == list(range(1,9*m+1))
                   for part in self.parts)
        assert len({frozenset(row) for row in self.circuit.clauses}) == 9*m

    def lift(self, word, tags):
        """One bit for each row chooses which false terminal gets the first tag."""
        if not valid(self.old,word) or not 0 <= tags < 1 << self.m:
            raise ValueError("incompatible original word or tag index")
        expanded = word | sum((1-literal(word,x)) << (t-1) for x,t in self.complement.items())
        result = 0
        for i,row in enumerate(self.rows):
            digit = tuple(literal(expanded,x) for x in row)
            yes = digit.index(1)
            a,b = [j for j in range(3) if j != yes]
            if (tags >> i) & 1:
                a,b = b,a
            result |= ((1 << (3*yes)) | (2 << (3*a)) | (4 << (3*b))) << (9*i)
        if not valid(self.circuit,result):
            raise ArithmeticError("invalid positive lift")
        return result

    def decode(self, word):
        if not valid(self.circuit,word):
            raise ValueError("not a positive service word")
        old = sum(literal(word,x)<<i for i,x in enumerate(self.names))
        if not valid(self.old,old):
            raise ArithmeticError("failed backtrace to guarded inputs")
        return old

    def prism(self):
        return compile_exact_one_prism(self.circuit)


def three_use_marker(variables, cnf, padding):
    return ThreePositiveUses(guarded_exact_one(variables,cnf,padding))


def original_ground(job, word, index=0):
    """Original logical spin word at a full positive assignment and a filling index."""
    v = job.circuit.variables
    if not valid(job.circuit,word) or not 0 <= index < job.ground_factor:
        raise ValueError("expected a positive service solution and valid filling index")
    if job.source_edges!=2*v or len(job.circuit.clauses)!=v:
        raise ValueError("expected three service uses with two chain edges")
    shore = nx.bipartite.color(job.prism)
    n = len(shore)
    result = sum(y<<x for x,y in shore.items())
    radices = []
    for i,(left,right) in enumerate(job.prism.edges()):
        fills = edge_options(0,shore[left],shore[right],(0,)*12)[1][0]
        active = 0 if shore[left] else 5
        if 3 <= i < 3+2*v:
            name,phase = divmod(i-3,2)
            want = literal(word,name+1)^phase
            fills = [w for w in fills if (w>>(active+3))&1==want]
        elif 3+2*v <= i < 3+3*v:
            row = job.circuit.clauses[i-3-2*v]
            want = tuple(literal(word,x) for x in row)
            fills = [w for w in fills
                     if tuple((w>>(active+j))&1 for j in (5,6,3))==want]
        radices.append(len(fills))
        index,pos = divmod(index,len(fills))
        result |= fills[pos] << (n+12*i)
    if index or prod(radices)!=job.ground_factor:
        raise ArithmeticError("unexpected number of logical lifts")
    if any(((result>>a)^(result>>b))&1!=t for a,b,t in job.checks):
        raise ArithmeticError("failed signed port pairing")
    site, offset = job.probe
    if ((result>>site)&1)^offset != literal(word,job.circuit.marker):
        raise ArithmeticError("probe marker mismatch")
    return result
