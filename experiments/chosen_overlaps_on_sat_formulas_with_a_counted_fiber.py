"""A large chosen overlap in a genuine gate of a uniquely satisfiable, two-phase SAT calibration."""

from collections import defaultdict
from operator import and_,or_,xor

from received_two_phase_sat_shift_formulas import (
    ReceivedShiftFormula,make_formula,measurement_width,raw_score,template,
)
from transversal_violations_as_ternary_source_loss import gate_clauses


def joined_formula(width,a,b,kernel,*,corrupt=False):
    """Compile K on the low bits of the old shift into the final observed parity."""
    gates=template(width,"exact")
    final=(1<<width)-1
    extra=gates.outputs[final,final]
    original=make_formula(width,"exact",a,b)
    rows=[c for c in original if c not in ((extra,),(-extra,))]
    prior=next(c[0]>0 for c in original if len(c)==1 and abs(c[0])==extra)
    body=width-2
    kernel=tuple(tuple(c) for c in kernel)
    if any(not 1<=abs(v)<=body for c in kernel for v in c):
        raise ValueError("the embedded count circuit must use only the body bits")
    last=gates.last
    def add(op,left,right):
        nonlocal last
        if abs(left)==abs(right):
            old_op=op
            same=left==right
            op=lambda x,_:old_op(x,x if same else 1-x)
            right=width+1 if abs(left)!=width+1 else width+2
        last+=1
        rows.extend(gate_clauses(left,right,last,op))
        return last
    def constant(bit):
        return add(lambda _x,_y:bit,width+1,width+2)
    def expression(lit):
        return (1 if lit>0 else -1)*(width+abs(lit))
    branches=[]
    for clause in kernel:
        if not clause:
            branches.append(constant(0))
            continue
        term=expression(clause[0])
        for v in clause[1:]:
            term=add(or_,term,expression(v))
        branches.append(term)
    result=branches[0] if branches else constant(1)
    for val in branches[1:]:
        result=add(and_,result,val)
    output=add(lambda x,_:x,result,width+1)
    last_pin=add(xor,extra,output)
    correct=all(any(((b>>(abs(lit)-1))&1)==(lit>0) for lit in c) for c in kernel)
    rows.append((last_pin if prior^correct^corrupt else -last_pin,))
    return rows


def recover_truth(rows,target):
    parents=sorted({abs(v) for c in rows for v in c}-{target})
    if len(rows)!=4 or len(parents)!=2:
        raise ValueError("a registered binary gate requires four rows on two earlier inputs")
    truth={}
    for c in rows:
        if len(c)!=3 or {abs(v) for v in c}!=set(parents+[target]):
            raise ValueError("wrong gate scope")
        signs={abs(v):v>0 for v in c}
        index=int(not signs[parents[0]])+2*int(not signs[parents[1]])
        if index in truth:
            raise ValueError("a gate input case was repeated")
        truth[index]=int(signs[target])
    return parents[0],parents[1],sum(bit<<i for i,bit in truth.items())


class ReceivedFiberFormula:
    def __init__(self,clauses):
        self.clauses=tuple(tuple(c) for c in clauses)
        pins=[c[0] for c in self.clauses if len(c)==1]
        self.width=measurement_width(len(pins))
        base=template(self.width,"exact")
        self.mask=(1<<self.width)-1
        self.tag=3<<(self.width-2)
        extra=base.outputs[self.mask,self.mask]
        if (len({abs(x) for x in pins})!=len(pins)
                or {abs(t) for t in pins if abs(t)<=base.last}!=set(base.outputs.values())-{extra}):
            raise ValueError("the old observation pins do not match")
        groups=defaultdict(list)
        core=[]
        for clause in self.clauses:
            if not clause:
                raise ValueError("an empty displayed gate clause is invalid")
            if max(map(abs,clause))<=base.last:
                core.append(clause)
            elif len(clause)!=1:
                groups[max(map(abs,clause))].append(clause)
        # Only the low-weight pins are used to reconstruct the pristine first table.
        self.base=ReceivedShiftFormula([*core,(extra,)])
        self.circuit=[]
        available=set(range(self.width+1,2*self.width-1))
        top=base.last+len(groups)
        if len(groups)<2 or max(map(abs,pins))!=top:
            raise ValueError("the final observed gate must be the circuit output")
        for z in range(base.last+1,top+1):
            l,r,table=recover_truth(groups[z],z)
            if z==top:
                if (l,r,table)!=(extra,top-1,6):
                    raise ValueError("the embedded circuit must change the final observed parity")
            elif l not in available or r not in available:
                raise ValueError("the count circuit reads outside its declared body")
            self.circuit.append((l,r,table))
            available.add(z)
        self.high_start=base.last+1

    def kernel_at(self,z):
        env={self.width+i+1:(z>>i)&1 for i in range(self.width-2)}
        for pos,(l,r,table) in enumerate(self.circuit[:-1],self.high_start):
            env[pos]=(table>>(env[l]+2*env[r]))&1
        return env[self.high_start+len(self.circuit)-2]

    def sparse_row(self,is_first,index):
        row=self.base.sparse_row(is_first,index)
        if not is_first:
            return row
        (slope,sign),=row.items()
        if slope&self.tag!=self.tag:
            return {slope:sign}
        address=self.tag if self.kernel_at(slope&~self.tag) else self.tag|1
        return {address:1}

    def first_bit(self,x,y):
        (s,g),=self.sparse_row(True,y).items()
        return ((s&x).bit_count()+(g<0))%2

    def second_bit(self,u,v):
        return self.base.second_bit(u,v)

    def complete(self,pair):
        values=self.base.gates.extension(*pair)
        for l,r,table in self.circuit:
            values.append((table>>(values[l]+2*values[r]))&1)
        return raw_score(self.clauses,values),values

    def enumerated_scaled(self,u,v):
        """Independent finite sum. This routine enumerates the entire named fiber."""
        total=0
        for y in range(1<<self.width):
            g=self.sparse_row(True,y).get(u,0)
            total+=g*(1-2*((y&v).bit_count()%2))
        return total*(1-2*self.second_bit(u,v))
