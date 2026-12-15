"""Exact correction of a noisy tag by repeated coherent prefix transfers."""
from math import pi,cos,sin,sqrt,ceil,log2
import numpy as np
from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden
from reversing_the_exact_cubic_answer_with_a_noisy_pad import H,entropy


def pulse(q):
    k=2*ceil(.5/sqrt(q))
    return k,pi/(2*k)


def direct(q,a):
    k,r=pulse(q)
    u=hidden(3)[0][a,::2]
    # Alice holds the prefix x, pad l, trit sign bit d and the direction.
    # Bob holds suffix v. The input labels are purified at the last index.
    state=np.zeros((8,2,2,16))
    for i in range(8):
        x,pad,d=i//4,i//2%2,i%2
        for v in range(2):
            err=(-1)**(pad^d)!=u[2*v+x]
            state[i,0,v,2*i+v]=sqrt((q if err else 1-q)/8)
    rot=np.array([[cos(r),-sin(r)],[sin(r),cos(r)]])
    price=np.zeros(3)
    signed=np.ones((16,3,2,16))
    for i in range(8):
        # Local -guess times Bob's genuine phase on a nonblank message.
        for j in (1,2):
            for v in range(2):
                signed[2*i+1,j,v]*=-(-1)**((i//2%2)^(i%2))*u[j-1+2*v]
    for t in range(1,k+1):
        state=np.einsum('ij,xjvr->xivr',rot,state)
        msg=np.zeros_like(signed)
        msg[::2,0]=state[:,0]
        for i in range(8):
            msg[2*i+1,1+i//4]=state[i,1]
        a0=np.sum(msg[:,1:]**2)
        pred=(1-q)*(t%2)*sin(r)**2+q*sin(t*r)**2
        assert abs(pred-a0)<1.e-11
        bound=entropy([pred,1-pred])+pred
        for cost,B in enumerate((2,0)):
            if B==0:
                msg*=signed
            # Pure state on both sides, message and reference.
            info=(H(msg,[1,B])+H(msg,[B,3])-H(msg,[B])-H(msg,[B,1,3]))/2
            assert -1.e-11<info<bound+1.e-11
            assert abs(H(msg,[1])-bound)<1.e-10
            price[cost]+=info
            price[2]+=bound
        state[:,0]=msg[::2,0]
        for i in range(8):
            state[i,1]=msg[2*i+1,1+i//4]
    for i in range(8):
        for v in range(2):
            guess=(-1)**((i//2%2)^(i%2))
            err=int(guess!=u[i//4+2*v])
            assert abs(state[i,1-err,v,2*i+v])<1.e-12
    assert abs(np.sum(state**2)-1)<1.e-11
    return price


def rates(q,h):
    k,r=pulse(q)
    a=(1-q)*sin(r)**2
    # Sum over the crossings of the prefix of each length in both directions.
    expense=0
    for t in range(1,k+1):
        prob=a*(t%2)+q*sin(t*r)**2
        expense+=(h-1)*(2*entropy([prob,1-prob])+h*prob)
    ledger=sqrt(q)*(h*h+h*log2(1/q))
    assert expense<100*ledger
    if h==4097:
        assert expense>=sqrt(q*(1-q))*(h*h//4-3*(h-1))
    return expense


if __name__=="__main__":
    for q in (.5,1/16,2.**-10,2.**-14):
        k,r=pulse(q)
        out,back,wires=np.mean([direct(q,a) for a in range(8)],axis=0)
        assert abs(wires-rates(q,2))<1.e-9
        dephased=(1-cos(2*r)**k)/2
        wrong=q*(1-dephased)+(1-q)*dephased
        print(q,k,"out, back, wire upper, dephased wrong",out,back,wires,wrong)
    for exponent in (14,20,32):
        print(exponent,'large upper',rates(2.**-exponent,4097))
