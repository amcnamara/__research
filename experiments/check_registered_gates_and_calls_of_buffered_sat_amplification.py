"""Audit a submitted last-weight gate stream, its actual tagged register, and its mean calls."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import (
    CircuitDevice, DyadicFilter, choose_outcome, draw_at_frame, ordinary_reference, outcome_weights,
    marker_gates, zero_phase,
)
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_private_frames_and_last_cell_native_passage import socket_fixture
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL, HardEquations
from included_rows_at_one_common_sat_temperature import grid_weight
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


class BooleanDiagram:
    """Reduced ordered Boolean decision diagram over individual input wires."""
    def __init__(self, width):
        self.width = width
        self.nodes = [(width,0,0),(width,1,1)]
        self.unique = {}

    def node(self,var,low,high):
        if low==high:
            return low
        key=var,low,high
        if key not in self.unique:
            self.unique[key]=len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    @lru_cache(None)
    def op(self,table,a,b):
        if a<2 and b<2:
            return (table>>(2*a+b))&1
        i,l,r=self.nodes[a]
        j,x,y=self.nodes[b]
        k=min(i,j)
        return self.node(k,self.op(table,l if i==k else a,x if j==k else b),
                         self.op(table,r if i==k else a,y if j==k else b))

    @lru_cache(None)
    def restrict(self,root,var,bit):
        i,left,right=self.nodes[root]
        if i>var:
            return root
        if i==var:
            return (left,right)[bit]
        return self.node(i,self.restrict(left,var,bit),self.restrict(right,var,bit))

    @lru_cache(None)
    def number(self,root,at=0):
        if root<2:
            return root<<(self.width-at)
        i,left,right=self.nodes[root]
        return (self.number(left,i+1)+self.number(right,i+1))<<(i-at)

    def circuit(self,gates):
        inputs=[self.node(i,0,1) for i in range(self.width)]
        wires=inputs+[0]*(self.width-1)
        phase=0
        for gate,target,controls in gates:
            if gate=='Z':
                assert not controls
                phase=self.op(6,phase,wires[target])
                continue
            assert gate=='X'
            enabled=1
            for wire,expected in controls:
                value=wires[wire] if expected else self.op(6,wires[wire],1)
                enabled=self.op(8,enabled,value)
            wires[target]=self.op(6,wires[target],enabled)
        assert not any(wires[self.width:])
        return inputs,wires[:self.width],phase


@lru_cache(None)
def observed_marker(block,flag,label,program_bits):
    table=BooleanDiagram(flag+1)
    initial,final,phase=table.circuit(block)
    assert phase==0 and final[:flag]==initial[:flag]
    toggled=table.op(6,initial[flag],final[flag])
    predicates=[table.restrict(toggled,label,v) for v in (0,1)]
    b=flag-program_bits
    count=1<<b
    totals=[table.number(p)//(1<<(program_bits+1)) for p in predicates]
    assert max(totals)==count
    favored=totals.index(count)
    n=totals[1-favored]
    # Independently test the exact tag subset, reading threshold bits from MSB down.
    less,equal=int(n==count),int(n!=count)
    for k in reversed(range(b)):
        digit=initial[program_bits+k]
        wanted=(n>>k)&1
        if wanted:
            less=table.op(14,less,table.op(8,equal,table.op(6,digit,1)))
        equal=table.op(8,equal,digit if wanted else table.op(6,digit,1))
    assert predicates[favored]==1 and predicates[1-favored]==less and n>0
    return DyadicFilter(b,n,favored)


@lru_cache(None)
def check_zero_phase(block,data):
    diagram=BooleanDiagram(data)
    initial,final,phase=diagram.circuit(block)
    assert initial==final and diagram.number(phase)==1
    for i in range(data):
        phase=diagram.restrict(phase,i,0)
    assert phase==1
    return True


class SubmittedCircuitReplay:
    """Read the emitted elementary gates and certify the compression used to run them."""
    def __init__(self,oracle):
        self.oracle=oracle
        self.calls=Counter()
        self.observed=set()

    def __call__(self,wires,gates,flag,label,rng):
        ops=list(gates)
        q=self.oracle.dimension.bit_length()-1
        assert wires==2*flag+1 and ops[0]==('U',None,()) and label==self.oracle.label_bit
        tag=[('H',i,()) for i in range(q,flag)]
        assert ops[1:1+len(tag)]==tag
        first_z=next((i for i,g in enumerate(ops) if g[0]=='Z'),len(ops))
        start=ops[:first_z]
        marker=tuple(start[1+len(tag):])
        test=observed_marker(marker,flag,label,q)
        self.observed.add((test.tag_bits,test.threshold,test.favored))
        if first_z==len(ops):
            k=0
        else:
            after=first_z+1+len(marker)+len(tag)+1
            assert ops[first_z:after]==[('Z',flag,()),*marker,*reversed(tag),('Udag',None,())]
            next_u=next(i for i in range(after,len(ops)) if ops[i][0]=='U')
            assert check_zero_phase(tuple(ops[after:next_u]),flag+1)
            one=ops[first_z:next_u]+start
            k,rem=divmod(len(ops)-first_z,len(one))
            assert rem==0 and all(ops[j:j+len(one)]==one for j in range(first_z,len(ops),len(one)))
        counts=Counter(op[0] for op in ops)
        assert (counts['U'],counts['Udag'])==(k+1,k)
        self.calls.update(counts)
        # Class sizes and the common reflection were recovered from submitted gates.
        return choose_outcome(outcome_weights(self.oracle,test,k),rng)


def window_intervals(p,windows,precision=100):
    """Rigorously enclose the average success of each mixed Grover window.

    If y[k+1]=2c y[k]-y[k-1]+roundoff, an earlier error propagates with
    Chebyshev coefficient |U_d(c)|<=d+1. The accumulated absolute rounding
    error at step k is at most k(k+1)/2 integer units in this representation.
    """
    scale=1<<precision
    last,current=-scale,scale
    n,d=p.numerator,p.denominator
    lows=highs=0
    bounds={}
    for k in range(max(windows)):
        error=k*(k+1)//2
        low=max(0,abs(current)-error)
        high=abs(current)+error
        low_prob=max(0,min(scale,n*low*low//(d*scale)))
        high_prob=max(0,min(scale,-((-n*high*high)//(d*scale))))
        lows+=low_prob
        highs+=high_prob
        size=k+1
        if size in windows:
            bounds[size]=((p+F(lows,size*scale))/2,(p+F(highs,size*scale))/2)
        last,current=current,2*(d-2*n)*current//d-last
    return bounds


def expected_calls(p,test):
    """Eight attempts per doubling window, then repeat at the last window."""
    cap=test.window
    sizes=[1]
    while sizes[-1]<cap:
        sizes.append(min(cap,2*sizes[-1]))
    bounds=window_intervals(p,set(sizes))
    def price(index):
        # Probability bounds rounded outwards to control the size of rational powers.
        scale=1<<60
        def probability(size):
            value=bounds[size][index]*scale
            integer=value.numerator//value.denominator if index==0 else -((-value.numerator)//value.denominator)
            return F(integer,scale)
        cost=F(cap+1,2)/probability(cap)
        for m in reversed(sizes[:-1]):
            success=probability(m)
            miss=1-success
            cost=F(m+1,2)*sum(miss**i for i in range(8)) + miss**8*cost
        return cost
    return price(1),price(0)


def expected_controls():
    # Compare the recurrence intervals to exact independent integer circuit masses.
    comparison=0
    for a,b,w,s in product((1,4),(1,2),(F(1,2),F(5,8)),(-2,-1,1,2)):
        oracle,_,x=preparation(a,b)
        test=DyadicFilter.for_frame(w,s)
        p=(1-x)*(1 if s<0 else w**s)+x*(1 if s>0 else w**(-s))
        bounds=window_intervals(p,set(range(1,13)))
        total=F(0)
        for k in range(12):
            weights=outcome_weights(oracle,test,k)
            total+=F(sum(weights[1]),sum(map(sum,weights)))
            mixed=(p+total/(k+1))/2
            low,high=bounds[k+1]
            assert low<=mixed<=high and high-low<F(1,1<<85)
            comparison+=1
    print('Exact circuit comparisons with certified success intervals',comparison)
    for s in (1,2):
        w=grid_weight(COLD_CELL)
        test=DyadicFilter.for_frame(w,s)
        x=F(1,1+16**(2*s))
        for hot in (x,0):
            p=hot+(1-hot)*w**s
            low,high=expected_calls(p,test)
            assert high-low<F(1,1000000) and high<1/p
            print('S',s,'hot',hot,'forward+inverse mean in millionths',
                  int(low*1000000),-(-high*1000000//1),
                  'unamplified mean floor',int(1/p),flush=True)


def reject_wrong_gates():
    test=DyadicFilter.for_frame(grid_weight(COLD_CELL),1)
    m=marker_gates(test,2,1)
    block=zero_phase(2+test.tag_bits+1)
    checked=0
    # Throw away the uncomputation, or flip one input to the common zero phase.
    gate,target,controls=block[0]
    changed=((controls[0][0],1),controls[1])
    for verify,args in ((observed_marker,(tuple(m[:-1]),2+test.tag_bits,1,2)),
                        (check_zero_phase,(tuple([(gate,target,changed),*block[1:-1],(gate,target,changed)]),
                                           2+test.tag_bits+1))):
        try:
            verify(*args)
        except AssertionError:
            checked+=1
        else:
            raise AssertionError('a corrupted circuit passed its symbolic audit')
    return checked


def original_submission(decor):
    native,keep=socket_fixture(decor,Random(291770+decor),copies=64)
    rec=native.restriction(keep,1<<3)
    f=BufferedSitePrograms(rec,len(native.sites),2)
    rows=[rec[i] for i in f.changed]
    s=2-decor
    j=len(rows)
    rng=Random(473661+decor)
    wanted=sum(1<<i for i in rng.sample(range(j),(j+s)//2))
    g=HardEquations([(r,h^((wanted>>i)&1)) for i,(r,h) in enumerate(rows)],f.sites,(1<<j)-1).draw(rng)
    assert f.imbalance(g)==s
    oracle,_,_=preparation(16**s,1)
    replay=SubmittedCircuitReplay(oracle)
    device=CircuitDevice(2,1,replay)
    y,receipt=draw_at_frame(f,g,grid_weight(COLD_CELL),device,ordinary_reference,rng)
    assert replay.observed=={(27*s,524643**s,1)}
    loss,word=native.complete(y)
    assert loss==literal_loss(native.printed,word,{abs(v) for row in native.printed for v in row})
    assert (loss,receipt.forward,receipt.inverse)==((624,289,238),(741,32,11))[decor]
    assert (replay.calls['U'],replay.calls['Udag'])==(receipt.forward,receipt.inverse)
    print('Registered submission',bool(decor),'tag assignments priced',1<<(27*s),
          'actual submitted gates',sum(replay.calls.values()),'U/inverse',receipt.forward,receipt.inverse,
          'score',loss,'original clauses',len(native.printed),flush=True)


if __name__=='__main__':
    expected_controls()
    print('Corrupted threshold and common-zero-reflection rejections',reject_wrong_gates(),flush=True)
    for decorated in (False,True):
        original_submission(decorated)
