"""Recognize signed local addition tables, count witnesses and restore every named bit."""

from functools import cache
from itertools import permutations, product
from random import SystemRandom

from affine_selector_fourier_groups import affine_space
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from learning_quaternary_witness_codes import QuaternaryGroup, addition_clauses
from partial_native_pins_from_sampler_supports import basis
from projecting_native_parity_errors import xor_columns
from redrawing_sat_words_from_clause_parities import project


DIGITS = tuple(range(4))
PERMUTATIONS = tuple(permutations(DIGITS))


def opposite(frame):
    """The opposite of the named value zero identifies one of three perfect matchings."""
    return frame.index(frame[0] ^ 2)


@cache
def addition_catalog():
    catalog = {}
    for a,b,c in product(PERMUTATIONS,repeat=3):
        outputs = tuple(c.index((u+v)%4) for u in a for v in b)
        catalog.setdefault(outputs,(a,b,c))
    return catalog


def signed_packet(registers, ports, frames, last):
    """A proper 3-CNF print with unique private bits for three arbitrary port bijections."""
    if (len(ports) != 3 or len(set(ports)) != 3 or len(frames) != 3
            or any(not 0 <= v < len(registers) for v in ports)):
        raise ValueError("three distinct registers and three frames are required")
    if last < max(bit for pair in registers for bit in pair):
        raise ValueError("new private names must follow the declared register bits")
    rows = []
    names = {}
    for j,(v,frame) in enumerate(zip(ports,frames)):
        if sorted(frame) != list(DIGITS):
            raise ValueError("a port frame must permute the four values")
        low, high = registers[v]
        for bit in range(2):
            truth = tuple(w >> bit & 1 for w in frame)
            constant = truth[0]
            mask = (truth[1]^constant)+2*(truth[2]^constant)
            if mask == 3:
                last += 1
                for l,h in product((0,1),repeat=2):
                    forbidden = l,h,1^l^h^constant
                    rows.append(tuple(-x if a else x for x,a in zip((low,high,last),forbidden)))
                literal = last
            else:
                literal = (low if mask == 1 else high)*(-1 if constant else 1)
            names[1+j+3*bit] = literal
    names[7],names[8] = last+1,last+2
    for clause in addition_clauses():
        rows.append(tuple(names[abs(l)]*(1 if l > 0 else -1) for l in clause))
    return (tuple(ports),tuple(rows)),last+2


class PacketTable:
    def __init__(self, registers, ports, rows):
        self.ports = tuple(ports)
        if len(self.ports) != 3 or len(set(self.ports)) != 3 or any(
                not 0 <= v < len(registers) for v in self.ports):
            raise ValueError("invalid triple of register indices")
        self.rows = tuple(tuple(row) for row in rows)
        if any(len(row) != 3 or len({abs(x) for x in row}) != 3 or 0 in row for row in self.rows):
            raise ValueError("expected proper signed ternary clauses")
        raw = tuple(bit for v in self.ports for bit in registers[v])
        self.helpers = tuple(sorted({abs(x) for row in self.rows for x in row}-set(raw)))
        names = {x:j+1 for j,x in enumerate((*raw,*self.helpers))}
        masks = literal_masks(tuple(names[abs(x)]*(1 if x > 0 else -1) for x in row)
                              for row in self.rows)
        fills = {}
        for local in range(1 << len(names)):
            if loss(masks,local) == 0:
                port_word = local & 63
                if port_word in fills:
                    raise ValueError("a surviving port word has more than one private completion")
                fills[port_word] = local >> 6
        outputs = []
        for x,y in product(DIGITS,repeat=2):
            zs = [z for z in DIGITS if x+4*y+16*z in fills]
            if len(zs) != 1:
                raise ValueError("the port relation is not a Latin table")
            outputs.append(zs[0])
        self.outputs = tuple(outputs)
        try:
            self.frames = addition_catalog()[self.outputs]
        except KeyError as exc:
            raise ValueError("the port relation is not an isotope of cyclic addition") from exc
        self.fills = fills

    def lift(self, digits):
        index = sum(digits[v] << (2*j) for j,v in enumerate(self.ports))
        local = self.fills[index]
        return sum((local >> j & 1) << (name-1) for j,name in enumerate(self.helpers))


class ModFourFiber:
    """Solve Ax=b using unit pivots, then the binary system on the remaining low bits."""

    def __init__(self, width, equations):
        self.width = width
        stride = width+1
        group = QuaternaryGroup(stride)
        rows = []
        for terms,target in equations:
            value = ((target & 1) + ((target >> 1 & 1) << stride)) << width
            for j,a in terms.items():
                if not 0 <= j < width:
                    raise ValueError("equation uses an undeclared column")
                value |= ((a & 1) + ((a >> 1 & 1) << stride)) << j
            rows.append(value)
        pivots = []
        for j in range(width):
            r = len(pivots)
            i = next((i for i in range(r,len(rows)) if rows[i] >> j & 1),None)
            if i is None:
                continue
            rows[r],rows[i] = rows[i],rows[r]
            pivot = rows[r]
            if pivot >> (stride+j) & 1:
                pivot = group.inverse(pivot)
            rows[r] = pivot
            clear = (0,group.inverse(pivot),group.multiply(pivot,pivot),pivot)
            for i,row in enumerate(rows):
                coeff = (row >> j & 1)+2*(row >> (stride+j) & 1)
                if i != r and coeff:
                    rows[i] = group.multiply(row,clear[coeff])
            pivots.append(j)
        selected = set(pivots)
        self.free = tuple(j for j in range(width) if j not in selected)
        self.units = tuple(zip(pivots,rows[:len(pivots)]))
        even_rows = rows[len(pivots):]
        self.count = 0
        if any(row >> width & 1 for row in even_rows):
            return
        binary = [(project(row >> stride,self.free),row >> (stride+width) & 1) for row in even_rows]
        solved = affine_space(len(self.free),binary)
        if solved is not None:
            self.low_dimension,self.low_forms = solved
            self.count = 1 << (len(self.free)+self.low_dimension)

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise ValueError("index outside the quaternary solution fiber")
        seed = ((index % (1 << self.low_dimension)) << 1) | 1
        high_seed = index >> self.low_dimension
        lo = sum(((form & seed).bit_count()%2) << v for v,form in zip(self.free,self.low_forms))
        hi = sum((high_seed >> i & 1) << v for i,v in enumerate(self.free))
        stride = self.width+1
        free_low,free_high = lo,hi
        for j,row in self.units:
            high = row >> stride
            rhs = (row >> self.width & 1)+2*(high >> self.width & 1)
            used = (row & free_low).bit_count()
            used += 2*((row & free_high).bit_count()+(high & free_low).bit_count())
            digit = (rhs-used)%4
            lo |= (digit & 1) << j
            hi |= (digit >> 1) << j
        return tuple((lo >> j & 1)+2*(hi >> j & 1) for j in range(self.width))


class SignedAdditionNetwork:
    """The inputs contain named clauses, packet boundaries, and the two bits per register."""

    def __init__(self, registers, packets, *, names=None, pins=None):
        self.registers = tuple(tuple(p) for p in registers)
        raw = [bit for pair in self.registers for bit in pair]
        if any(len(p) != 2 for p in self.registers) or len(set(raw)) != len(raw) or any(
                type(bit) is not int or bit < 1 for bit in raw):
            raise ValueError("registers need disjoint pairs of positive bit names")
        self.packets = tuple(PacketTable(self.registers,vs,rows) for vs,rows in packets)
        used = set(raw)
        incident = [set() for _ in self.registers]
        for p in self.packets:
            if used.intersection(p.helpers):
                raise ValueError("packet-private names occur at another port or packet")
            used.update(p.helpers)
            for v,f in zip(p.ports,p.frames):
                incident[v].add(opposite(f))
        self.names = max(used,default=0) if names is None else names
        if type(self.names) is not int or self.names < max(used,default=0):
            raise ValueError("a bit exceeds the declared width")
        self.free_bits = tuple(i for i in range(1,self.names+1) if i not in used)
        pins = {} if pins is None else dict(pins)
        if any(not 0 <= v < len(self.registers) or w not in DIGITS for v,w in pins.items()):
            raise ValueError("invalid register pin")
        self.pins = pins
        self.conflicts = tuple(i for i,ps in enumerate(incident) if len(ps) > 1 and i not in pins)
        self.columns = tuple(i for i,ps in enumerate(incident) if len(ps) <= 1 and i not in pins)
        self.charts = {i:next(p for p in PERMUTATIONS if not incident[i] or opposite(p) in incident[i])
                       for i in self.columns}
        self.column_index = {v:i for i,v in enumerate(self.columns)}
        self.fibers = []
        self.count = self.projection_size = 0
        skeleton = self._projected_skeleton()
        if skeleton is None:
            return
        origin,directions = skeleton
        self.projection_size = 1 << len(directions)
        for j in range(self.projection_size):
            values = origin ^ xor_columns(directions,j)
            fixed = {v:values >> (2*i) & 3 for i,v in enumerate(self.conflicts)}
            fixed.update(pins)
            fiber = self._solve_branch(fixed)
            if fiber.count:
                self.fibers.append((fixed,fiber))
                self.count += fiber.count << len(self.free_bits)

    def _projected_skeleton(self):
        if not self.conflicts:
            return 0,()
        equations = []
        for p in self.packets:
            mask = rhs = 0
            for v,frame in zip(p.ports,p.frames):
                c = frame[0] & 1
                local = ((frame[1]&1)^c)+2*((frame[2]&1)^c)
                mask |= local << (2*v)
                rhs ^= c
            equations.append((mask,rhs))
        for v,digit in self.pins.items():
            equations.extend((1 << (2*v+j),digit >> j & 1) for j in (0,1))
        solved = affine_space(2*len(self.registers),equations)
        if solved is None:
            return None
        dim,forms = solved
        chosen = [forms[2*v+j] for v in self.conflicts for j in (0,1)]
        columns = [sum((f >> j & 1) << i for i,f in enumerate(chosen)) for j in range(dim+1)]
        return columns[0],tuple(basis(columns[1:]).values())

    def _solve_branch(self, fixed):
        equations = []
        for p in self.packets:
            terms = {}
            rhs = 0
            for v,f,s in zip(p.ports,p.frames,(1,1,-1)):
                if v in fixed:
                    rhs -= s*f[fixed[v]]
                else:
                    chart = self.charts[v]
                    c = f[chart.index(0)]
                    a = (f[chart.index(1)]-c)%4
                    assert a % 2 and all(f[x] == (a*chart[x]+c)%4 for x in DIGITS)
                    terms[self.column_index[v]] = s*a
                    rhs -= s*c
            equations.append((terms,rhs))
        return ModFourFiber(len(self.columns),equations)

    def unrank(self, index):
        if not 0 <= index < self.count:
            raise ValueError("index outside the named solutions")
        padding = index % (1 << len(self.free_bits))
        index >>= len(self.free_bits)
        # The same coefficient matrix occurs on every feasible right-hand side.
        branch,inside = divmod(index,self.fibers[0][1].count)
        fixed,fiber = self.fibers[branch]
        digits = [0]*len(self.registers)
        for v,x in fixed.items():
            digits[v] = x
        for v,x in zip(self.columns,fiber.unrank(inside)):
            digits[v] = self.charts[v].index(x)
        bits = sum((digits[i] >> j & 1) << (bit-1)
                   for i,pair in enumerate(self.registers) for j,bit in enumerate(pair))
        for p in self.packets:
            bits |= p.lift(digits)
        return bits | sum((padding >> j & 1) << (bit-1) for j,bit in enumerate(self.free_bits))

    def draw(self, rng=None):
        if not self.count:
            raise ValueError("no witness exists on this input")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self.count))

    def physical_sampler(self, retained, *, tolerance=None):
        """Use the balanced print of the input, adding unit clauses for supplied register pins."""
        from completing_balanced_physical_witnesses import balanced_full_sampler
        if not self.count:
            raise ValueError("balanced witness completion requires a satisfiable source")
        rows = [row for p in self.packets for row in p.rows]
        for v,digit in self.pins.items():
            rows.extend((name if digit >> j & 1 else -name,) for j,name in enumerate(self.registers[v]))
        return balanced_full_sampler(self.names,rows,retained,self.draw,tolerance=tolerance)
