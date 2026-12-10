"""Compile and read a guarded SAT marker at two individually fair unmeasured physical names."""

from dataclasses import dataclass
from itertools import product
from math import prod

import networkx as nx

from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference, edge_options
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations, port_layout
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check


@dataclass
class GuardedExactOne:
    variables: int
    clauses: tuple
    marker: int


def guarded_exact_one(variables, cnf, padding):
    if type(variables) is not int or type(padding) is not int or min(variables,padding)<0:
        raise ValueError("expected nonnegative variable and padding counts")
    marker = variables+padding+1
    zero = marker+1
    count = zero
    exact = [(zero,zero,-zero)]

    def fresh():
        nonlocal count
        count += 1
        return count

    def conjunction(a,b):
        if a==b or b==-zero:
            return a
        if a==-zero:
            return b
        if a==-b or zero in (a,b):
            return zero
        output,p,q,r = (fresh() for _ in range(4))
        exact.extend(((p,q,a),(r,output,-a),(q,output,-b)))
        return output

    value = -zero
    for clause in cnf:
        failure = -zero
        for literal in clause:
            if type(literal) is not int or not 1<=abs(literal)<=variables:
                raise ValueError("literal outside the supplied input")
            failure = conjunction(failure,-literal)
        value = conjunction(value,-failure)
    for variable in range(1,marker):
        # At marker zero every primary and padding bit is zero. The slack is unique.
        exact.append((variable,fresh(),-marker))
    exact.append((marker,fresh(),-value))
    return GuardedExactOne(count,tuple(exact),marker)


@dataclass
class GuardedPrism:
    circuit: GuardedExactOne
    prism: nx.Graph
    checks: tuple
    taps: tuple
    source_edges: int
    spare: int
    probe: tuple

    def physical(self,case):
        matching = list(physical_port_equations(case,self.checks))
        site,offset = self.probe
        names,target = physical_spin_check(case,(site,),offset)
        # The first 28 bits have the calibrated xor. The final two bits have raw xor equal to the flag.
        matching.extend(((names[i],names[i+1]),target if i==0 else 0) for i in range(0,28,2))
        return tuple(matching),names[-2:]

    def decoder(self,case):
        return tuple(physical_spin_check(case,(v,),offset) for v,offset in self.taps)

    @property
    def ground_factor(self):
        return 3**(self.spare+3)*2**(self.source_edges//2)


def compile_exact_one_prism(circuit,prism_side=None):
    if not 1<=circuit.marker<=circuit.variables:
        raise ValueError("the readout must name a circuit variable")
    relations=[tuple((abs(lit)-1,int(lit<0)) for lit in row) for row in circuit.clauses]
    layout=port_layout(circuit.variables,relations,prism_side,reserve=circuit.marker-1)
    return GuardedPrism(circuit,*layout)


def compile_guarded_prism(variables,cnf,padding,prism_side=None):
    return compile_exact_one_prism(guarded_exact_one(variables,cnf,padding),prism_side)


class ThreeFillShore:
    """Sum actual original edge words subject to the received logical comparisons on one shore."""

    def __init__(self,law,old,rows):
        self.old,self.n=old,law.n
        self.fills=[edge_options(0,(old>>u)&1,(old>>v)&1,(0,)*12)[1][0] for u,v in law.ends]
        if any(len(options)!=3 for options in self.fills):
            raise ValueError("expected three original mixed-end ground words per edge")
        graph=nx.empty_graph(len(self.fills))
        factors=[]
        for _,mask,rhs in rows:
            rhs ^= (mask&old).bit_count()%2
            interior=mask>>law.n
            terms=[]
            while interior:
                bit=interior&-interior
                terms.append(divmod(bit.bit_length()-1,12))
                interior ^= bit
            scope=tuple(sorted({edge for edge,_ in terms}))
            if len(scope)>2:
                raise ValueError("the residual comparison spans more than two edge interiors")
            if len(scope)==2:
                graph.add_edge(*scope)
            local=tuple((scope.index(edge),self.fills[edge],position) for edge,position in terms)
            table={}
            for state in product(range(3),repeat=len(scope)):
                digit=sum((choices[state[i]]>>position)&1 for i,choices,position in local)%2
                table[state]=int(digit==rhs)
            factors.append((scope,table))
        order,self.width=fill_order(graph)
        self.steps=[]
        for variable in order:
            touched=[(s,t) for s,t in factors if variable in s]
            factors=[(s,t) for s,t in factors if variable not in s]
            rest=tuple(sorted({x for scope,_ in touched for x in scope if x!=variable}))
            bag=(variable,*rest)
            tables=[(tuple(bag.index(x) for x in s),t) for s,t in touched]
            choices={}
            for assignment in product(range(3),repeat=len(rest)):
                weights=[]
                for digit in range(3):
                    state=(digit,*assignment)
                    weights.append(prod(t[tuple(state[i] for i in ix)] for ix,t in tables))
                choices[assignment]=tuple(weights)
            self.steps.append((variable,rest,choices))
            factors.append((rest,{key:sum(w) for key,w in choices.items()}))
        self.count=prod(t[()] for scope,t in factors)

    def draw(self,rng):
        values=[0]*len(self.fills)
        for v,rest,choices in reversed(self.steps):
            values[v]=draw_index(choices[tuple(values[i] for i in rest)],rng)
        return self.old | sum(fills[v] << (self.n+12*j) for j,(fills,v)
                              in enumerate(zip(self.fills,values,strict=True)))


class ComparedGroundFillings:
    def __init__(self,law,fiber):
        if law.uncut or law.field:
            raise ValueError("the two homogeneous original shores are required")
        self.shores=[ThreeFillShore(law,old,fiber.logical)
                     for old in (law.shore,law.shore^((1<<law.n)-1))]
        self.target,self.floor=fiber.target,law.floor
        self.weights=[s.count for s in self.shores]
        self.count=sum(self.weights)
        if not self.count:
            raise ValueError("the original floor is empty in this sector")

    def measure(self):
        return {self.target:(self.floor,self.count)}

    def ground_word(self,target,floor,count,rng):
        if (target,floor,count)!=(self.target,self.floor,self.count):
            raise ValueError("incorrect comparison-sector ground request")
        return self.shores[draw_index(self.weights,rng)].draw(rng)


class ComparedPrismReference(ConditionalCyclicReference):
    def make_minima(self):
        return ComparedGroundFillings(self.law,self.fiber)
