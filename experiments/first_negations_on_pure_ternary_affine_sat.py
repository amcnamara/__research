"""Both recursive first-inversion restrictions on ordinary positive proper-SAT permissions."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import comb

from a_binary_matroid_threshold_on_literal_sat_permissions import EvaluationField, reed_solomon_program
from three_named_cells_in_a_proper_sat_permission_grid import permission_index


@dataclass(frozen=True)
class Check:
    names: tuple
    parity: int
    permission: int | None

    def clauses(self):
        return [tuple(-v if mask >> i & 1 else v for i,v in enumerate(self.names))
                for mask in range(8) if mask.bit_count()%2 != self.parity]


class AffinePrint:
    def __init__(self):
        self.names = 0
        self.inputs = 0
        self.checks = []
        self.root = None
        self.root_pin = None

    def allocate(self, count=1):
        start = self.names+1
        self.names += count
        return tuple(range(start, self.names+1))

    def add(self, names, parity=0, permission=None):
        if len(names) != 3 or len(set(names)) != 3 or min(names)<1 or max(names)>self.names:
            raise ValueError("a parity packet needs three distinct allocated names")
        self.checks.append(Check(tuple(names),parity,permission))

    def optional(self, names):
        self.add(names, permission=self.inputs)
        self.inputs += 1

    def active(self, mask, *, pinned=True):
        if not 0 <= mask < 1 << self.inputs:
            raise ValueError("control word exceeds the projected cube")
        return [row for i,row in enumerate(self.checks) if (pinned or i != self.root_pin)
                and (row.permission is None or not mask >> row.permission & 1)]

    def required_rows(self, mask, *, pinned=True):
        return [c for equation in self.active(mask,pinned=pinned) for c in equation.clauses()]

    def permission_vector(self, mask, *, pinned=True):
        raw = bytearray([1])*(8*comb(self.names,3))
        for row in self.required_rows(mask,pinned=pinned):
            raw[permission_index(self.names,row)] = 0
        return raw

    def split_occurrences(self):
        """Name every occurrence and enforce consecutive equalities by local forced-zero ports."""
        new = AffinePrint()
        new.inputs = self.inputs
        mentions = defaultdict(list)
        for row in self.checks:
            names = new.allocate(3)
            for v,copy in zip(row.names,names):
                mentions[v].append(copy)
            new.add(names,row.parity,row.permission)
        new.root_pin = self.root_pin
        new.root = mentions[self.root][0]
        for occurrences in mentions.values():
            for a,b in zip(occurrences,occurrences[1:]):
                terminal, = new.allocate()
                new.add((a,b,terminal))
                new.force_zero(terminal)
        return new

    def force_zero(self, terminal):
        """Vertex equations of a K4 with the 01 edge subdivided. Their sum is terminal."""
        edges = ((0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(4,1))
        names = self.allocate(len(edges))
        for vertex in range(5):
            ports = [name for name,edge in zip(names,edges) if vertex in edge]
            if vertex == 4:
                ports.append(terminal)
            self.add(ports)


def ordered_xor_leaf(host, zeros, old_names):
    """All 2*t^3 independently signed old ternary XOR choices, including coincident indices."""
    left, middle, right, shifted = [host.allocate(old_names) for _ in range(4)]
    terminal, = host.allocate()
    for a,b,c,other in zip(left,middle,right,shifted):
        host.add((a,b,zeros[0]))
        host.add((c,b,zeros[0]))
        host.add((other,b,terminal))
    for i,j,k in product(range(old_names), repeat=3):
        for first in (left[i],shifted[i]):
            host.optional((first,middle[j],right[k]))
    return terminal


def binary_rank_leaf(host, zeros, field_bits, coefficient_count, length):
    program, outputs = reed_solomon_program(EvaluationField(field_bits),coefficient_count,length)
    copies = [program.add_named_output(v) for v in outputs]
    local = {}
    for v in range(1,len(program.values)):
        if program.pad <= v <= program.pad+2:
            local[v] = zeros[v-program.pad]
        else:
            local[v], = host.allocate()
    for i in range(7,len(program.rows),4):
        block = program.rows[i:i+4]
        names = tuple(map(abs,block[0]))
        if set(block) != set(Check(names, 0, None).clauses()):
            raise ValueError("the compiled linear program contains a non-XOR gate")
        host.add(tuple(local[v] for v in names))
    for v in copies:
        host.optional((local[v],zeros[0],zeros[1]))
    terminal, = host.allocate()
    for i in range(1,program.dimension+1):
        host.optional((terminal,local[i],zeros[0]))
    return terminal


def recursive_print(depth, leaf, *parameters):
    if depth < 0:
        raise ValueError("negative recursion depth")
    host = AffinePrint()
    zeros = host.allocate(4)
    for triple in combinations(zeros,3):
        host.add(triple)

    def build(level):
        if not level:
            return leaf(host,zeros,*parameters)
        left = build(level-1)
        right = build(level-1)
        fresh = leaf(host,zeros,*parameters)
        host.add((left,right,fresh))
        return left

    host.root = build(depth)
    host.root_pin = len(host.checks)
    host.add((host.root,zeros[1],zeros[2]),1)
    return host


def solve_equations(names, checks):
    """Return an actual named word by binary elimination, or None for contradiction."""
    basis = {}
    for row in checks:
        vector = sum(1 << (v-1) for v in row.names)
        rhs = row.parity
        while vector:
            p = vector.bit_length()-1
            if p not in basis:
                basis[p] = (vector,rhs)
                break
            prev, value = basis[p]
            vector ^= prev
            rhs ^= value
        if not vector and rhs:
            return None
    word = 0
    for p,(vector,rhs) in sorted(basis.items()):
        if (vector & word).bit_count()%2 != rhs:
            word |= 1 << p
    assert word.bit_length() <= names
    return word
