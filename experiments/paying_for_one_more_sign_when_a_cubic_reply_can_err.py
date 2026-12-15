"""Mean-error probes on the original noisy law. No actual inverse query."""
from math import sqrt,asin,log2
import numpy as np
from an_and_query_inside_the_noisy_cubic_return import group,table,tiles,half,H


def orbit():
    S=table(11,5,45)
    basis,F=tiles(S)
    M,N=group(4)
    assert len(F)==4 and len(M)==20160
    counts=np.zeros((2,*S.shape,2,2),int)
    for row,col,loc in F:
        for x in range(4):
            for y in range(4):
                z=(x&y).bit_count()%2
                u=M[:,x+4]
                v=N[:,y+8]
                rhs=S[row[u],col[v]]*loc[u]
                assert np.all(rhs==(-1)**z)
                bins=np.bincount(16*u+v,minlength=256)
                assert np.count_nonzero(bins)==(105,120)[z]
                assert len(set(bins))==2
                shift=bins.copy()*0
                for t in range(16):
                    corr=S[row[u],col[t]]
                    assert np.all(S[row[u],col[v^t]]*corr==(-1)**z)
                    shift+=np.bincount(16*u+(v^t),minlength=256)
                assert set(shift)=={0,len(M)//15}
                for i,j in zip(*shift.reshape(16,16).nonzero()):
                    for g in (1,-1):
                        # Use S(row,col[t]) = S(row,col[j]) * (-1)^z.
                        pad=g*S[row[i],col[j]]*(-1)**z
                        counts[z,row[i],col[j],int(pad<0),int(g<0)]+=shift[16*i+j]
    for it in counts:
        assert np.count_nonzero(it)==4*2*240 and len(set(it.ravel()))==2
    assert (counts[0]*counts[1]==0).all()
    print("mask 45, basis, two parity ratios then translated",basis,[256/105,256/120,256/240])
    # The fourth-corner failures may all be concentrated on a single label,
    # or states in suppressed rows. Test the tight dependence for each.
    for q in (.5,.01,2.**-24):
        correct=(S[:,:,None,None]==np.array([[1,-1],[-1,1]]))
        prior=np.where(correct,1-q,q)/(2*S.size)
        assert abs(prior.sum()-1)<1.e-13
        ratios=[]
        for n,wt in zip(counts,[1-q,q]):
            dist=n/n.sum()
            assert np.min(prior-.9375*wt*dist)>-1.e-15
            assert abs(np.max(dist/prior)*(15/16)*wt-1)<1.e-12
            ratios.append(float(np.max(dist/prior)))
        print("noise, maximal ratio vs true signed prior",q,ratios)


def Hb(x):
    return 0. if x in (0.,1.) else -x*log2(x)-(1-x)*log2(1-x)


def extra():
    # Alice receives b xor f, Bob b. A retained copy makes H(M|A)=0.
    # With the pair of labels purified externally the Fano cost is sharp.
    for e in (0.,1/1024,1/8,.5):
        psi=np.zeros((2,2,2,4))
        for b in (0,1):
            for f in (0,1):
                psi[b^f,b^f,b,2*b+f]=sqrt((e if f else 1-e)/2)
        c=half(psi,1,[2],[3])
        assert abs(c-Hb(e)/2)<1.e-11
        assert abs(H(psi,[1])-1)<1.e-11
        print("disagreement, extra half fee",e,c)
        # Same copy without retaining Alice's sign is more expensive at e>0.
        moved=psi.sum(axis=0)
        T=half(moved,0,[1],[2])
        assert abs(T-(1+Hb(e))/2)<1.e-11


def forward(q,pbad,verbose=False):
    S=table(3,1,2)
    # Alice's 8 labels x include u, pad and tag. Bob holds v and a qubit.
    # All final input copies survive. Suffix and prefix purify separately.
    def state(stage,sign=False,outputs=False):
        psi=np.zeros((8,4,4,8,2))
        for x in range(8):
            u=x//4
            guess=(x//2+x)%2
            for v in (0,1):
                neg=int(S[u,v]<0)
                wrong=neg^guess
                p=(q if wrong else 1-q)/8
                r=wrong*(1-pbad)
                rot=np.array([[sqrt(1-r),-sqrt(r)],[sqrt(r),sqrt(1-r)]])
                flag=np.array([1.,0.])
                if stage>=2:
                    flag=rot@flag
                if outputs:
                    flag=flag*np.array([1,-1])*(-1)**guess
                if stage==4:
                    assert outputs
                    flag=rot.T@flag
                if sign:
                    flag=flag*S[u,v]
                m=0 if stage in (0,3) else 2*u+guess
                psi[x,m,2*v:2*v+2,x,v]=sqrt(p)*flag
        assert abs(np.vdot(psi,psi)-1)<1.e-12
        return psi
    def record(signed):
        start,first,second,last=[state(i,signed) for i in range(4)]
        fees=[half(first,1,[2],[3,4]),half(second,1,[0],[3,4])]
        def info(p):
            return H(p,[3])+H(p,[2,4])-H(p,[2,3,4])
        return fees,info(start),info(last)
    fees,x,y=record(False)
    same,X,Y=record(True)
    assert np.allclose(fees,same,atol=1.e-12)
    C=sum(fees)
    e=pbad*q
    z=2*sqrt(e*(1-e))
    assert y-x<=2*fees[0]+1.e-11 and X-Y<=2*fees[1]+1.e-11
    a,b=state(3,outputs=True),state(3,sign=True)
    assert abs(np.vdot(a,b)-(1-2*e))<1.e-12
    assert abs(X-x)<=2*C+abs(Y-y)+1.e-11
    assert abs(Y-y)<=min(5*asin(z),3*z+(1+z)*Hb(z/(1+z)))+1.e-11
    undo=[half(state(2,outputs=True),1,[2],[3,4]),
          half(state(4,outputs=True),1,[0],[3,4])]
    if pbad==0:
        assert abs(Y-y)<1.e-12
    if pbad in (0,1):
        assert np.allclose(undo,fees[::-1])
    if verbose:
        print("q, bad miss, fees, actual reverse",q,pbad,fees,undo)
        print("two forward gains, initial gap, final gap, z",y-x,X-Y,X-x,Y-y,z)
    return abs(undo[1]-fees[0])


def rates():
    # Finite two-forward certificate vs the costs paid by individual rounds.
    for h in (64,4097):
        for q in (.5,2.**-16,2.**-128,2.**-640):
            e=q/4
            z=2*sqrt(e*(1-e))
            last=sum(min((min(j,h-j)+4)*asin(z),
                         (min(j,h-j)+2)*z+(1+z)*Hb(z/(1+z)))
                     for j in range(1,h))
            rank=(h*h//4-5/3-2*(h-1))
            gap=rank*sqrt(q*(1-q))-last/2
            if h>1000:
                assert gap>0.
            print("h,q,lower/(sqrt(q) h^2)",h,q,gap/(sqrt(q)*h**2))
    # A rare error or a bad output concentrated on a single orbit.
    # Both must be priced before the independent repetitions at fixed input.
    for d in range(2,10):
        for c in (.5,.9,.97):
            a=1-2.**-d
            if a<=c:
                continue
            for q in (.5,1/23,2.**-15):
                for t in (0,1/3,.5,1):
                    e0=t*c*q/(a*(1-q))
                    e1=(1-t)*c/a
                    assert abs(a*((1-q)*e0+q*e1)-c*q)<1.e-12
                    assert 1-e1-e0>=1-c/a-1.e-12
                    delta=1-c/a
                    # Midpoint threshold, via Chebyshev at variance 1/4.
                    r=int(3/(delta**2))+1
                    assert 1/(r*delta**2)<1/3
    print("fixed-input amplification and threshold checked")


def shared_settings():
    # A common random bit chooses whether to send x or a constant.
    # The second copy has independent settings, yet uses the same inputs.
    def fare(k,choices):
        psi=np.zeros((2*len(choices),1<<k,2*len(choices),3))
        for index,pattern in enumerate(choices):
            for r,(x,y) in enumerate(((0,0),(0,1),(1,0))):
                psi[2*index+x,x*pattern,2*index+y,r]=1/sqrt(3*len(choices))
        return half(psi,1,[2],[3])
    base=fare(1,[1])
    single=fare(1,[0,1])
    repeat=fare(2,range(4))
    assert abs(single-base/2)<1.e-12 and abs(repeat-3*base/4)<1.e-12
    assert repeat<2*single
    print("fixed, random, two parallel",base,single,repeat)


if __name__=="__main__":
    orbit()
    extra()

    rates()
    shared_settings()
    assert max(forward(q,pbad,q==1/16 and pbad in (0,.25))
               for pbad in (0,.25,.5,1)
               for q in (1/4096,1/16,.5))>1.e-5
