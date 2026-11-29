"""Emit the actual addressed cost rows and register mixers of the marker circuit."""

from itertools import combinations

from alternating_heads_in_native_phases import cycle_clauses
from check_sat_loss_at_five_row_junctions import print_native


class NativeTokenCompiler:
    def __init__(self, program, decorated):
        self.program = program
        self.decorated = decorated
        self.stride = 4*program.bits
        self.anchor, _, self.blocks = print_native(cycle_clauses(program.k), decorated)
        _, allocations = program.printed_roles(decorated)
        self.reg, self.ports, _, _ = allocations[0]
        self.ports = dict(self.ports)
        self.block = {}
        self.orbit = {self.anchor:(self.anchor,), 1:tuple(range(1,program.k+1))}
        for slot, row in enumerate(self.blocks[:self.stride]):
            private = sorted({abs(v) for clause in row for v in clause if abs(v)>self.anchor})
            for v in private:
                self.block[v] = slot
                self.ports[v] = -row[0][1]
                self.orbit[v] = tuple(v+i*self.stride*len(private) for i in range(program.k))
        self.shift_leaf = -self.blocks[0][0][1]
        self.donor = -self.blocks[1][-3][1]
        self.receiver = -self.blocks[2][-3][1]

    def addressed_rows(self, slot, row):
        return tuple(self.blocks[i*self.stride+slot][row] for i in range(self.program.k))

    def incidence(self, data, to_head, right=False):
        port = self.ports[data]
        slot = self.block[data]
        if data != port:
            yield ("private_swap", data, port)
        target = 1 if to_head else port
        row_index = 6+2*self.decorated if right else 0
        source_literal = self.blocks[slot][row_index][2]
        yield ("h", target)
        yield ("row", slot, row_index)
        if source_literal > 0:
            yield ("phase", port, 4)
        yield ("h", target)
        if data != port:
            yield ("private_swap", data, port)

    def cx(self, x, y):
        yield from self.incidence(x, True)
        yield from self.incidence(y, False)
        yield from self.incidence(x, True)

    def swap(self, x, y):
        yield from self.cx(x,y)
        yield from self.cx(y,x)
        yield from self.cx(x,y)

    def ccx(self, x, y, z):
        wires = (x,y,z)
        yield ("h", z)
        for size in range(1,4):
            for group in combinations(wires,size):
                exponent = 1 if size%2 else -1
                if size == 1:
                    yield ("phase", group[0], exponent)
                else:
                    for wire in group:
                        yield from self.incidence(wire,True)
                    yield ("phase", 1, exponent)
                    for wire in reversed(group):
                        yield from self.incidence(wire,True)
        yield ("h", z)

    def broadcast(self, x, y):
        yield from self.cx(x,self.donor)
        yield from self.swap(y,self.receiver)
        yield ("h",self.anchor)
        yield ("row",1,-3)
        yield ("h",self.anchor)
        yield ("h",self.receiver)
        yield ("row",2,-3)
        yield ("h",self.receiver)
        yield ("h",self.anchor)
        yield ("row",1,-3)
        yield ("h",self.anchor)
        yield from self.swap(y,self.receiver)
        yield from self.cx(x,self.donor)

    def shift(self, x):
        yield from self.swap(x,self.shift_leaf)
        for right in (True,False):
            for to_head in (True,False,True):
                yield from self.incidence(self.shift_leaf,to_head,right)
        yield from self.swap(x,self.shift_leaf)

    def instruction(self, logical):
        op, *wires = logical
        data = [self.reg[name] for name in wires]
        if op == "x":
            yield ("x",data[0])
        elif op == "cx":
            yield from self.cx(*data)
        elif op == "ccx":
            yield from self.ccx(*data)
        elif op == "shift":
            yield from self.shift(*data)
        elif op == "broadcast":
            yield from self.broadcast(*data)
        else:
            raise ValueError(f"unknown logical operation {op}")

    def gates(self):
        for logical in self.program.gates():
            yield from self.instruction(logical)
        for to_head in (True,False,True):
            yield from self.incidence(self.reg["output"],to_head)
