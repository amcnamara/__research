"""Recover two phase evaluators and complete witnesses using only numbered measurement CNF clauses."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from operator import and_, xor

from transversal_violations_as_ternary_source_loss import gate_clauses


def low_points(width):
    return (0, *(1 << i for i in range(width)),
            *((1 << i) | (1 << j) for i,j in combinations(range(width),2)))


def submasks(mask):
    value=mask
    while True:
        yield value
        if not value:
            break
        value=(value-1)&mask


def permutation(word,width,*,inverse=False):
    """The first two coordinates are separate from the nonlinear triangular suffix."""
    result=word
    for i in range(4,width):
        source=result if inverse else word
        result ^= (((source>>(i-1)) & (source>>(i-2))) & 1) << i
    return result


def paired_quadratic(word,width):
    return sum(((word>>i)&3)==3 for i in range(0,width-1,2)) % 2


def reference(mode,x,y,width):
    if mode=="dense":
        return paired_quadratic(x,width)^paired_quadratic(y,width)
    label=((x & permutation(y,width)).bit_count() & 1)
    if mode=="marked":
        label ^= (x&y&3)==3
    return int(label)


def dual_bit(mode,u,v,width):
    if mode=="dense":
        return reference(mode,u,v,width)
    bit=(v & permutation(u,width,inverse=True)).bit_count() & 1
    if mode=="marked":
        bit ^= (u&v&3)==3
    return int(bit)


def raw_score(clauses,values):
    return sum(not any(bool(values[abs(lit)])==(lit>0) for lit in clause) for clause in clauses)


class GateTemplate:
    def __init__(self,width,mode):
        if width<5 or mode not in ("exact","marked","dense") or (mode=="dense" and width%2):
            raise ValueError("unsupported shift-cell width or mode")
        self.width=width
        self.mode=mode
        self.gates=[]
        self.clauses=[]
        self.outputs={}
        self.last=2*width
        a=tuple(range(1,width+1))
        b=tuple(range(width+1,2*width+1))
        points=low_points(width)
        all_bits=(1<<width)-1
        dense_left={}
        for t in (*points,all_bits):
            y=tuple(-bit if (t>>i)&1 else bit for i,bit in enumerate(b))
            if mode=="dense":
                right=self.fold_xor([self.binary(and_,y[i],y[i+1]) for i in range(0,width,2)])
            else:
                p=list(y)
                for i in range(4,width):
                    p[i]=self.binary(xor,y[i],self.binary(and_,y[i-1],y[i-2]))
                intercept=self.fold_xor([self.binary(and_,bit,v) for bit,v in zip(a,p,strict=True)])
                if mode=="marked":
                    marks={}
                    low_right=self.binary(and_,y[0],y[1])
            for x in ((all_bits,) if t==all_bits else points):
                if mode=="dense":
                    if x not in dense_left:
                        shifted=[-bit if (x>>i)&1 else bit for i,bit in enumerate(a)]
                        dense_left[x]=self.fold_xor([self.binary(and_,shifted[i],shifted[i+1])
                                                     for i in range(0,width,2)])
                    value=self.binary(xor,dense_left[x],right)
                else:
                    value=self.fold_xor([intercept]+[v for i,v in enumerate(p) if (x>>i)&1])
                    if mode=="marked":
                        key=x&3
                        if key not in marks:
                            l0=-a[0] if key&1 else a[0]
                            l1=-a[1] if key&2 else a[1]
                            marks[key]=self.binary(and_,self.binary(and_,l0,l1),low_right)
                        value=self.binary(xor,value,marks[key])
                self.last+=1
                self.outputs[x,t]=self.last
                self.clauses.extend(((-value,self.last),(value,-self.last)))
                self.gates.append((self.last,None,value,0))

    def binary(self,operation,left,right):
        self.last+=1
        self.clauses.extend(gate_clauses(left,right,self.last,operation))
        self.gates.append((self.last,operation,left,right))
        return self.last

    def fold_xor(self,values):
        result=values[0]
        for value in values[1:]:
            result=self.binary(xor,result,value)
        return result

    @staticmethod
    def read_wire(values,wire):
        return values[abs(wire)] ^ (wire<0)

    def extension(self,a,b):
        if not 0<=a<1<<self.width or not 0<=b<1<<self.width:
            raise ValueError("candidate exceeds the named primary registers")
        values=[0]*(self.last+1)
        for i in range(self.width):
            values[i+1]=(a>>i)&1
            values[self.width+i+1]=(b>>i)&1
        for target,op,left,right in self.gates:
            bit=self.read_wire(values,left)
            values[target]=bit if op is None else op(bit,self.read_wire(values,right))
        return values


@lru_cache(maxsize=4)
def template(width,mode):
    return GateTemplate(width,mode)


def make_formula(width,mode,a,b,*,corrupt=False):
    """Fixture writer. Only the returned clauses may be passed to the receiver."""
    gates=template(width,mode)
    rows=list(gates.clauses)
    final=(1<<width)-1
    for (x,y),wire in gates.outputs.items():
        bit=reference(mode,x^a,y^b,width)
        bit ^= corrupt and x==y==final
        rows.append((wire if bit else -wire,))
    return rows


def canonical_clauses(rows):
    return Counter(tuple(sorted(clause)) for clause in rows)


def measurement_width(pin_count):
    width=5
    def required(m):
        return (1+m+m*(m-1)//2)**2+1
    while required(width)<pin_count:
        width+=1
    if required(width)!=pin_count:
        raise ValueError("the measurement pins do not form the registered roster")
    return width


class ReceivedShiftFormula:
    def __init__(self,clauses):
        self.clauses=tuple(tuple(c) for c in clauses)
        pins=[c[0] for c in self.clauses if len(c)==1]
        width=measurement_width(len(pins))
        if len({abs(t) for t in pins})!=len(pins):
            raise ValueError("each observation wire needs exactly one unit clause")
        observed=canonical_clauses(c for c in self.clauses if len(c)!=1)
        modes=("exact","marked","dense") if width%2==0 else ("exact","marked")
        for mode in modes:
            gates=template(width,mode)
            if len(gates.clauses)==sum(observed.values()) and canonical_clauses(gates.clauses)==observed:
                break
        else:
            raise ValueError("the numbered gate clauses do not implement a registered reference")
        pin_bits={abs(lit):int(lit>0) for lit in pins}
        if set(pin_bits)!=set(gates.outputs.values()):
            raise ValueError("the unit clauses pin the wrong gate outputs")
        self.width,self.mode,self.gates=width,mode,gates
        measured={xy:pin_bits[z] for xy,z in gates.outputs.items()}
        self.points=low_points(width)
        # Interpolate the received sign at arbitrary addresses; no shift is an input.
        self.terms={}
        for sx in self.points:
            ys=[]
            for sy in self.points:
                bit=sum(measured[x,y] for x in submasks(sx) for y in submasks(sy))%2
                if bit:
                    ys.append(sy)
            if ys:
                self.terms[sx]=tuple(ys)
        self.row_cache={}
        self.measured=measured

    def row(self,y):
        if y not in self.row_cache:
            self.row_cache[y]=tuple(sx for sx,ys in self.terms.items()
                                    if sum((sy&y)==sy for sy in ys)%2)
        return self.row_cache[y]

    def first_bit(self,x,y):
        return sum((sx&x)==sx for sx in self.row(y))%2

    def second_bit(self,u,v):
        return dual_bit(self.mode,u,v,self.width)

    def complete(self,pair):
        values=self.gates.extension(*pair)
        return raw_score(self.clauses,values),values

    def sparse_row(self,is_first,index):
        """Exact coefficients of the received affine or single-quadratic row."""
        if self.mode=="dense":
            raise ValueError("the designated rows have a flat spectrum")
        if is_first:
            terms=self.row(index)
            sign=-1 if 0 in terms else 1
            slope=sum(s for s in terms if s.bit_count()==1)
            quad=[s for s in terms if s.bit_count()==2]
            if any(s!=3 for s in quad):
                raise ValueError("received row has a quadratic outside the registered pair")
            marked=bool(quad)
        else:
            sign=1
            slope=permutation(index,self.width,inverse=True)
            marked=self.mode=="marked" and index&3==3
        if not marked:
            return {slope:sign}
        return {slope^t:Fraction((-1 if t==3 else 1)*sign,2) for t in range(4)}

    def last_scaled(self,u,v):
        """Return 2^m times the actual pre-final amplitude on the registered YES shifted laws."""
        side=1<<self.width
        d=1-2*self.second_bit(u,v)
        if self.mode=="dense":
            off=self.first_bit(0,0)
            lx=sum((self.first_bit(1<<i,0)^off)<<i for i in range(self.width))
            ly=sum((self.first_bit(0,1<<i)^off)<<i for i in range(self.width))
            bit=off^paired_quadratic(u^lx,self.width)^paired_quadratic(v^ly,self.width)
            return d*(1-2*bit)
        # Every supported first frequency has the same upper bits as pi(y+b).
        slope=sum(s for s in self.row(0) if s.bit_count()==1)
        upper=(permutation(slope,self.width,inverse=True)^permutation(u,self.width,inverse=True)) & (side-4)
        total=0
        for low in range(4):
            y=upper^low
            total+=self.sparse_row(True,y).get(u,0)*(1-2*((v&y).bit_count()%2))
        return d*total
