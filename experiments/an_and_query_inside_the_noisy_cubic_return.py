"""The coherent return, its true four fees and the paid three-corner law."""
from math import sqrt
import numpy as np
from reversing_the_exact_cubic_answer_with_a_noisy_pad import H, launch
from reading_an_orthogonal_sign_across_a_cubic_cut import table


def half(psi,M,B,R):
    return (H(psi,B+[M])+H(psi,B+R)-H(psi,B)-H(psi,B+[M]+R))/2


def small():
    S=table(3,1,2)
    u=[1,0]
    assert np.array_equal(S[u],np.array([[-1,-1],[1,-1]]))
    H2=np.array([[1.,1.],[1.,-1.]])/sqrt(2)
    charged=[(0,0),(0,1),(1,0)]
    for g in (-1,1):
        def wire(x,y,c):
            # Alice's original answer is the unpadded tag, the sent
            # (prefix,guess) pair has two possible values on this rectangle.
            pad=g*S[u[x],0]
            guess=g*pad
            v=c*y
            Bob=guess*S[u[x],v]
            phase=Bob*guess*S[u[x],0]
            assert (pad*S[u[x],v]==g)==(x*c*y==0)
            return v,int(Bob<0),phase
        for x,y in [*charged,(1,1)]:
            amplitudes=np.zeros(2)
            for c in (0,1):
                v,o,phase=wire(x,y,c)
                amplitudes[c]=phase/sqrt(2)
            assert np.allclose(H2@amplitudes,np.eye(2)[x*y])
        fees=[]
        weights=np.zeros((2,2),int)
        for delivery in range(4):
            # A, M, B, retained X, retained Y and control, external RX RY
            psi=np.zeros((2,2,4,2,4,4))
            for x,y in charged:
                for c in (0,1):
                    v,o,phase=wire(x,y,c)
                    if delivery==0:
                        weights[x,v]+=1
                    b=2*v+(o if delivery in (1,2) else 0)
                    psi[u[x],u[x],b,x,2*y+c,2*x+y]=(phase if delivery>=2 else 1)/sqrt(6)
            side=[2,4] if delivery in (0,2) else [0,3]
            actual=half(psi,1,side,[5])
            control=half(psi,1,side[:1],[3,4,5])
            assert -1.e-11<actual<=control+1.e-11
            fees.append([float(actual),float(control)])
        assert np.array_equal(weights,[[3,1],[2,0]])
        assert np.allclose(fees,fees[::-1])
    print("effective sixths",weights.tolist(),"four half-fees vs original",fees)
    for q in (.5,1/16,2.**-14):
        old=sum(launch(2,q)[:2])/2
        print("q",q,"old cost",old,"converted cost",sum(t[0] for t in fees))
    # If tag and unpadded guess always agree with truth, the fourth
    # corner disappears; returning only the guess loses AND(1,1).
    assert np.allclose(H2@(H2[:,0]*1),np.eye(2)[0])


def span(B):
    vals=[0]
    for x in B:
        vals += [j^x for j in vals]
    assert len(vals)==len(set(vals))
    return np.array(vals)


def tiles(S):
    # These two physical controls have full column rank for the cross form.
    # Kill the quadratic suffix interactions before absorbing a linear term.
    left,rem=[],list(range(1,S.shape[1]))
    while rem:
        t=rem.pop(0)
        left.append(t)
        rem=[x for x in rem if S[0,x]*S[0,t]*S[0,x^t]*S[0,0]>0]
        for x in rem[:]:
            if x in rem and (x^t) in rem:
                rem.remove(x^t)
    V=span(left)
    remaining=set(range(S.shape[1]))
    frames=[]
    while remaining:
        base=min(remaining)
        B=V^base
        assert set(B)<=remaining
        remaining.difference_update(B)
        X=sum((S[:,base]*S[:,base^x]<0)<<i for i,x in enumerate(left))
        assert set(X)==set(range(len(V)))
        choices=np.array([np.flatnonzero(X==x) for x in range(len(V))]).T
        for A in choices:
            simple=S[A[:,None],B[None,:]]*S[A,base,None]
            assert np.array_equal(simple,np.array([[(-1)**(x&y).bit_count()
                                                    for y in range(len(V))]
                                                   for x in range(len(V))]))
            frames.append((A,B,S[A,base]))
    return left,frames


def group(d):
    # Every ordered basis and its dual, on all 2^d arguments.
    out=[]
    def extend(V):
        if len(V)==1<<d:
            out.append(V)
            return
        for x in range(1,1<<d):
            if x not in V:
                extend(V+[x^v for v in V])
    extend([0])
    M=np.array(out)
    p=np.array([x.bit_count()%2 for x in range(1<<d)])
    dual=sum(p[M[:,None,1<<j]&np.arange(1<<d)[None,:]]<<j for j in range(d))
    N=np.argsort(dual,axis=1)
    assert np.array_equal(p[M[:,:,None]&N[:,None,:]],
                          np.broadcast_to(p[np.arange(1<<d)[:,None]&np.arange(1<<d)],
                                          (len(M),1<<d,1<<d)))
    return M,N


def check_tiles():
    M,N=group(4)
    assert len(M)==20160
    cost=np.zeros((16,16),int)
    unpadded=np.zeros_like(cost)
    for x in range(4):
        for y in range(4):
            for c in (0,1):
                u=M[:,x+4]
                v=N[:,c*y+8]
                if (x&y)==0:
                    np.add.at(cost,(u,v),1)
                    np.add.at(unpadded,(M[:,x],N[:,c*y]),1)
    assert set(cost.ravel())=={0,18*len(M)//105}
    assert np.count_nonzero(cost)==105
    assert unpadded[0,0]==5*len(M)
    print("orthogonal pairs, max cell ratio vs uniform with and without padding",
          np.count_nonzero(cost),cost.max()*256/cost.sum(),unpadded.max()*256/cost.sum())
    for bits,mask in ((9,28),(11,45)):
        S=table(bits,bits//2,mask)
        B,F=tiles(S)
        assert len(B)==4
        orig=np.zeros((*S.shape,2,2),int)
        for row,col,local in F:
            for g in (1,-1):
                for u,v in zip(*cost.nonzero()):
                    pad=g*local[u]
                    assert S[row[u],col[v]]*pad==g
                    orig[row[u],col[v],int(pad<0),int(g<0)]+=cost[u,v]
            # Run all input pairs, all controls, and all linear masks
            # from this basis orbit, including the forbidden AND corner.
            for x in range(4):
                for y in range(4):
                    samples=[]
                    for c in (0,1):
                        u=M[:,x+4]
                        v=N[:,c*y+8]
                        samples.append(S[row[u],col[v]]*local[u])
                    assert np.all(samples[0]==1)
                    assert np.all(samples[1]==(-1)**(x&y).bit_count())
        assert np.count_nonzero(orig)==len(F)*2*105
        assert orig.sum()==len(F)*2*18*len(M)
        assert orig.max()*S.size*2*105==orig.sum()*256
        print("field, mask, isotropic basis, tiles, occupied source atoms",bits,mask,
              B,len(F),np.count_nonzero(orig))
    return M,N


def ledger():
    """Check product splitting in each direction on an actual signed tile."""
    S=table(11,5,45)
    A,B,local=tiles(S)[1][-1]
    p=lambda x,y:(x&y).bit_count()%2
    xor=lambda x:(x^(x>>1))&1
    first=np.zeros((4,2,4,3,3))
    second=np.zeros((4,2,8,3,3))
    extra=np.zeros((16,2,16,3,3))
    for x in range(4):
        for y in range(4):
            u,v=x+4,y+8
            p1=(x&1)*xor(y)
            p2=(y>>1)*xor(x)
            assert local[u]*(-1)**(p1^p2)==S[A[u],B[v]]
            assert p1^p2==p(x,y)
            if x&y:
                continue
            # Each synthetic AND reference has basis 00,01,10.
            i,j=2*(x&1)+(y&1),2*(x>>1)+(y>>1)
            first[x,xor(x),y,i,j]=1/3
            second[x,xor(y),2*y+xor(x),i,j]=1/3
            # An EPR bit b makes the two perfectly agreeing signs random.
            # Keep a copy on each side, coherently sending Alice's answer.
            for b in (0,1):
                extra[4*x+2*xor(y)+b,p1^b,4*y+2*xor(x)+b,i,j]=1/sqrt(18)
                assert b^p1==b^p2
    for psi,recv,refs in [(first,2,[3,4]),(second,0,[4,3]),(extra,2,[3,4])]:
        one=half(psi,1,[recv],refs[:1])
        two=half(psi,1,[recv,refs[0]],refs[1:])
        total=half(psi,1,[recv],refs)
        assert min(one,two)>-1.e-11
        assert abs(one+two-total)<1.e-11
        print("recipient, information and parts",recv,total,one,two)
    assert abs(total)<1.e-11 and abs(H(extra,[1])-1)<1.e-11


def upper():
    from math import pi,ceil,log2,sin,cos
    for t in (1,4,7,17,129,256,1024):
        h,q=64,2.**-14
        if t<4:
            # A single ordinary prefix pass, with the last site answering.
            print("cap, deliveries, upper",t,1,h*(h-1)//2)
            continue
        k=2*min(t//4,ceil(1/(2*sqrt(q))))
        assert 2*k<=t
        theta=pi/(2*k)
        R=np.array([[cos(theta),-sin(theta)],[sin(theta),cos(theta)]])
        psi=np.eye(2)[[0,0]]
        cost=0.
        for i in range(1,k+1):
            psi=psi@R.T
            psi[0,1]*=-1
            e=(1-q)*(i%2)*sin(theta)**2+q*sin(theta*i)**2
            assert abs(e-np.dot([1-q,q],psi[:,1]**2))<1.e-12
            cost+=(h-1)*(h*e-2*(e*log2(e)+(1-e)*log2(1-e)))
        assert np.allclose(psi,np.eye(2))
        print("cap, deliveries, upper",t,2*k,cost)


if __name__=="__main__":
    small()
    check_tiles()
    ledger()
    upper()
