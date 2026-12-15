"""Two successful report projections at asymmetric mixer prices.

Use public signed files on both orientations. Introduce phases only inside
the unknown mixer. Nothing in the first preparation sees a hidden label.
"""
from itertools import product as cartesian
from math import pi,sqrt

import numpy as np

from separating_initial_acceptance_and_report_overlap_in_verifier_training import (
    File, Axes, H, TARGET, axis, initial, product, score, close, limit
)
from counting_scarce_inverse_calls_in_a_signed_work_search import transfer

X=np.array([[0.,1.],[1.,0.]])


def rounded(phase,mixer,work,file):
    return file.verify(mixer.forward(np.outer(phase,work))).sum()


def dropped(phase,mixer,omega,file):
    # Tracing over word, including all of its coherences on work.
    return sum(rounded(phase,mixer,row,file) for row in omega)


def easy(side):
    data=File(1,side)
    u=data.target/4
    mix=Axes(data,np.array([.25,1/64,0]))
    f=np.outer(data.target,np.sqrt([1/32,15/32,1/2]))
    P,b,_,a,h=initial(data,mix,f,16)
    close(P,31/2048)
    close(b,271/1984)
    immediate=rounded(u,mix,u.conj()@a,data)
    discard=dropped(u,mix,a,data)
    close(discard,b)
    close(rounded(u,mix,np.eye(3)[0],data),.25)
    mat=transfer(1/P,8)
    keep=np.linalg.matrix_power(mat,2)[1,0]**2
    print("controlled",side,"P",P,"project",immediate,"trace",discard,
          "first",keep,"net",discard*keep)
    close(score(initial(data,mix,f,2,True)[3]),0.)


class Banks:
    """On non-target wires, apply D, rotation, two swaps, then S dagger."""
    def __init__(self,file,s,j,phases):
        d=1<<file.k
        assert len(phases)==2*d and j<d
        self.n,self.j,self.s,self.c=d,j,s,sqrt(1-s*s)
        self.phases=phases
        self.k=file.k
        self.d=4*d
        eye=np.eye(4*d)
        self.flat=np.ones(4*d)/sqrt(4*d)
        # Non-target word order b,z,index, low bit first.
        a=np.array([0,1,0,-1])/sqrt(2)
        self.alias=np.tile(a,d)/sqrt(d)
        minus=np.repeat((-1.)**np.arange(d),4)
        self.by_label=minus*self.alias
        self.Phi=np.repeat(eye[:d],4,axis=0)/sqrt(4*d)
        self.v=np.outer(self.alias,eye[d:2*d].sum(axis=0)/sqrt(d))
        self.ell=np.outer(self.flat,eye[2*d+j])
        special=(self.Phi+self.v)/sqrt(2)
        extra=np.outer(self.flat/sqrt(d)+sqrt(1-1/d)*self.alias,eye[3*d+1])
        self.swaps=[(target-np.outer(self.by_label,eye[i]))/sqrt(2)
                    for i,target in enumerate((special,extra))]
        for w in self.swaps:
            close(score(w),1.)
        close(np.vdot(*self.swaps),0)

    def diag(self,p,z):
        d=self.n
        for i,w in enumerate((self.alias,self.flat)):
            a=slice((1+i)*d,(2+i)*d)
            view=p[:,:,a]
            k=np.einsum("r,rtm->tm",w,view)*(z[i*d:(i+1)*d]-1)
            view+=np.einsum("r,tm->rtm",w,k)

    @staticmethod
    def coeff(x,p):
        return np.einsum("rm,rtm->t",x.conj(),p)

    def rotate(self,p,s):
        a,b=self.coeff(self.v,p),self.coeff(self.ell,p)
        p+=np.einsum("rm,t->rtm",self.v,(self.c-1)*a+s*b)
        p+=np.einsum("rm,t->rtm",self.ell,(self.c-1)*b-s*a)

    def swap(self,p):
        for w in self.swaps:
            p-=2*np.einsum("rm,t->rtm",w,self.coeff(w,p))

    def axis_change(self,v,undo):
        v=axis(v,0,TARGET.conj().T if undo else TARGET)
        for bit in range(1,3+self.k):
            gate=X if bit==1 else X@H if bit in (2,3) else H
            v=axis(v,bit,gate.T if undo else gate)
        return v

    def forward(self,v):
        p=np.array(v,complex).reshape(4*self.n,2,-1)
        self.diag(p,self.phases)
        self.rotate(p,self.s)
        self.swap(p)
        return self.axis_change(p.reshape(v.shape),False)

    def inverse(self,v):
        p=self.axis_change(v,True).reshape(4*self.n,2,-1)
        self.swap(p)
        self.rotate(p,-self.s)
        self.diag(p,self.phases.conj())
        return p.reshape(v.shape)


def signed(side,k):
    data=File(k,side)
    d=1<<k
    rng=np.random.default_rng(7621+10*side+k)
    ph=np.exp(2j*pi*rng.integers(0,256,size=2*d)/256)
    s=.25
    j=int(rng.integers(0,d))
    mix=Banks(data,s,j,ph)
    u=data.target/sqrt(8*d)
    eye=np.eye(4*d)
    f=data.target[:,None]*(eye[data.labels]+eye[3*d])/sqrt(2)
    assert len(data.rows)==7*k+1
    arbitrary=rng.normal(size=f.shape)+1j*rng.normal(size=f.shape)
    close(mix.inverse(mix.forward(arbitrary)),arbitrary)
    close(mix.forward(axis(arbitrary,0,X)),axis(mix.forward(arbitrary),0,X))
    x=f/sqrt(len(data.words))
    z=mix.forward(x)
    z[~data.good]=0
    P=score(z)
    h=z/sqrt(P)
    a=mix.inverse(h)
    b=score(x.T@a.conj())
    if k<=3:
        pc,bc,_,ac,hc=initial(data,mix,f,2)
        close(a,ac)
        close(h,hc)
        close(np.array([P,b]),[pc,bc])
        close(initial(data,mix,f,2,True)[0],0.)
    close(score(z[(data.words&1)!=side]),0.)
    close(P,1/4)
    close(b,(2/d+s*s*(1+1/d))/4)
    lam=(1/d+s*s)/2
    close(data.verify(h),eye[0])
    close(score(u.conj()@a),lam)
    close(rounded(u,mix,u.conj()@a,data),lam**2)
    close(rounded(u,mix,eye[2*d+j],data),s*s/2)
    # The actual public reader takes j from the rotation gate.
    if k<=3:
        close(dropped(u,mix,a,data),lam**2)
        image=np.stack([mix.forward(np.outer(u,z))[data.good].ravel()
                        for z in eye],axis=-1)
        spectrum=np.linalg.eigvalsh(image.conj().T@image)
        close(spectrum[:-2],0)
        close(spectrum[-2:],sorted([lam,1/d]))
        for _ in range(8):
            # A collision-safe arbitrary phase from a report, keeping all
            # alias partners at equal values. Every work output counts.
            z=np.exp(2j*pi*rng.random(8*d))
            for r in data.words:
                if r&2:
                    z[r]=z[r&~4]
            work=rng.normal(size=4*d)+1j*rng.normal(size=4*d)
            work/=sqrt(score(work))
            hit=rounded(u*z,mix,work,data)
            assert hit<=2/d+s*s*abs(work[2*d+j])**2+1e-10
    length=limit(s*s/32)
    # Each extra rotation uses one M and one inverse. No supplied basis.
    rates=[]
    for i in range(2):
        x=a.copy()
        for _ in range((length//4)*i):
            x-=2*np.outer(u,u.conj()@x)
            y=mix.forward(x)
            y[~data.good]*=-1
            x=mix.inverse(y)
        work=u.conj()@x
        result=rounded(u,mix,work,data)
        close(result,lam*np.sin((2*i*(length//4)+1)*np.arcsin(sqrt(lam)))**2)
        rates.append(result)
    print("bank",side,"d",d,"label",j,"angles",lam,1/d,"b",b,
          "observed",np.round(rates,8),"public",s*s/2)


def strip(file,mix,x,reverse=False):
    # Remove the known output basis with the empty mixer and identity
    # phases. This is a public circuit, never an inverse oracle.
    empty=Banks(file,0.,0,np.ones(2*mix.n))
    if reverse:
        return mix.inverse(empty.forward(x))
    return empty.inverse(mix.forward(x))


def missing_phase(side,k,t):
    d=1<<k
    data=File(k,side)
    u=data.target/sqrt(8*d)
    rng=np.random.default_rng(8756+side+k)
    z=np.exp(2j*pi*rng.random(2*d))
    s=.25
    c=sqrt(1-s*s)
    a=s*c**np.arange(t-1,-1,-1)
    a/=sqrt(score(a))
    results=[]
    for phased in (False,True):
        phi=z.copy()
        j=d-1
        if not phased:
            phi[d:]=1
        mix=Banks(data,s,j,phi)
        v=np.repeat(mix.v,2,axis=0)*data.target[:,None]/sqrt(2)
        output=strip(data,mix,v,True)
        detected=output[:,2*d:3*d].copy()
        close(score(detected),s*s)
        output[:,2*d:3*d]=0
        start=output/c
        # Conditioned on the failure of the immediate-address test, split
        # one vector across disjoint future times, no extra preparations.
        buf=np.zeros_like(v)
        waste=0.
        for coef in a:
            x=strip(data,mix,coef*start+buf)
            buf=np.zeros_like(v)
            buf[:,2*d:3*d]=x[:,2*d:3*d]
            waste+=score(x-buf)
        close(waste+score(buf),1)
        addr=np.sum(abs(detected)**2+c*c*abs(buf[:,2*d:3*d])**2,axis=0)
        hit=addr.sum()
        close(hit,addr[j])
        if not phased:
            close(hit,1-c**(2*t+2))
        close(rounded(u,mix,np.eye(4*d)[2*d+j]*sqrt(hit),data),hit*s*s/2)
        results.append(hit)
    print("address times",side,k,t,np.round(results,9))


def check_path(d,seq,rng):
    # Orthogonal modes are v_i, ell_i and two bypass modes. Add arbitrary
    # known unitaries, including transitions across all three types.
    from collections import defaultdict
    from training_without_inverting_a_mixer_that_relabels_its_work import unit
    n=2*d+2
    Q=seq.count(1)
    R=seq.count(-1)
    s=.25
    c=sqrt(1-s*s)
    v=np.r_[np.ones(d),np.zeros(d+2)]/sqrt(d)
    gates=[unit(rng,n) for _ in range(1+len(seq))]
    m=len(seq)+1
    if d==2:
        zz=np.array(list(cartesian(np.exp(2j*pi*np.arange(m)/m),repeat=2*d)))
        zz=np.c_[zz,np.ones((len(zz),2))]
    def depth(x):
        return sum(sum(max(0,-i) for i in k)*score(a) for k,a in x.items())
    def run(j):
        rot=np.eye(n)
        if j is not None:
            w=np.eye(n)[j+d]
            rot+=(c-1)*(np.outer(w,w)+np.outer(v,v))
            rot+=s*(np.outer(v,w)-np.outer(w,v))
        state={(0,)*(2*d):gates[0][:,0]}
        if d==2:
            dense=np.broadcast_to(gates[0][:,0],zz.shape)
        modes=[]
        usable=0.
        for op,gate in zip(seq,gates[1:]):
            before=depth(state)
            nxt=defaultdict(lambda:np.zeros(n,complex))
            for k,x in state.items():
                if op<0:
                    x=rot.T@x
                for i in range(n):
                    row=list(k)
                    if i<2*d:
                        row[i]+=op
                    nxt[tuple(row)][i]+=x[i]
            if op>0:
                mds={}
                for k,x in nxt.items():
                    used=np.array(k)<=0
                    pos=x[:2*d][~used]
                    neg=x[:2*d][used]
                    av=np.vdot(v,x)
                    # Uniform bank direction, not sum of all its weights.
                    mds[k]=(av,x[d:2*d].copy())
                    assert abs(sum(x[:d][~used[:d]])/sqrt(d))**2<=Q/d*score(pos)+1e-12
                    usable+=score(neg)
                modes.append(mds)
                close(depth(nxt),before-sum(score(x[:2*d][np.array(k)<=0])
                                             for k,x in nxt.items()))
            else:
                assert depth(nxt)<=before+1+1e-11
            state={k:gate@(rot@x if op>0 else x) for k,x in nxt.items()}
            if d==2:
                dense=((dense*zz)@rot.T if op>0 else (dense@rot)*zz.conj())@gate.T
        assert usable<=R+1e-10
        close(sum(score(x) for x in state.values()),1)
        if d==2:
            table=np.array(list(state.values()))
            close(table.T@table.conj(),dense.T@dense.conj()/len(dense))
        a=sum(abs(x[0])**2 for h in modes for x in h.values())
        assert a<=(sqrt(R)+Q/sqrt(d))**2+1e-10
        return state,modes
    empty,em=run(None)
    paid=loss=positive=low=0.
    for j in range(d):
        mark,mm=run(j)
        ov=sum(np.vdot(empty[k],x).real for k,x in mark.items())
        loss+=(1-ov)/d
        red=0.
        for e,a in zip(em,mm):
            for k,(ev,ew) in e.items():
                mv,mw=a[k]
                if k[d+j]<=0:
                    red+=abs(mw[j])**2
                else:
                    positive+=abs(ev)**2/d
                low+=abs(ew[j])**2/d
                paid+=(s*abs(ev*mw[j])+s*abs(ew[j]*mv)
                       +(1-c)*(abs(ev*mv)+abs(ew[j]*mw[j])))/d
        assert red<=R+1e-10
    close_low=Q/d
    assert low<=close_low+1e-10 and positive<=Q*Q/d+1e-10
    B=sqrt(R)+Q/sqrt(d)
    cap=s*(B*(sqrt(R)+sqrt(Q/d))+Q*sqrt(Q/d))+(1-c)*(B*B+Q/sqrt(d))
    assert paid<=cap+1e-10
    assert loss<=paid+2*s*R+1e-10
    return loss


def histories():
    rng=np.random.default_rng(41355)
    for d,depth in ((2,4),(8,3)):
        values=[check_path(d,seq,rng) for t in range(1,depth+1)
                for seq in cartesian((1,-1),repeat=t)]
        print("schedules",d,len(values),"mean losses",round(min(values),8),
              round(max(values),8))


def asymmetric(P,q,r):
    """One sweep with r and q/r powers of two, q >= r."""
    assert q>=r>=1 and not q&(q-1) and not r&(r-1)
    B=q//r
    # B independent attempts with exactly one inverse if there is a hit.
    failure=(1-P)**B
    up,back=B,1
    # This transfer has no attenuation on the incoming blank. The output
    # itself includes all other losses. P is only used by this audit.
    Z=1-P
    u=sqrt(B*P)
    mat=Z**((B-1)/2)*np.array([[Z,-u*Z],[u,1-B*P]])
    assert np.linalg.norm(mat,2)<=1+1e-11
    if Z:
        close(mat,transfer(1/P,B)@np.diag([1/sqrt(Z),1]))
    t=1
    while t<=r:
        hit=np.linalg.matrix_power(mat,t)[1,0]**2
        failure*=1-hit
        if t*u<=1/16:
            assert hit+1e-14>=t*t*B*P/4
        up+=t*B
        back+=t
        t*=2
    assert up==2*q and back==2*r
    if P*q*r>=1:
        assert failure<=1-1/4096
    return 1-failure


def unpromised():
    count=0
    worst=1.
    for a in range(16):
        for i in range(a+1):
            q,r=2**a,2**i
            for j in range(2*(a+i)+1):
                P=2.**(-j/2)
                hit=asymmetric(P,q,r)
                assert hit>=1/4096
                worst=min(worst,hit)
                count+=1
    print("unknown success",count,"least one sweep",round(worst,9))
    for side in (0,1):
        file=File(1,side)
        mix=Axes(file,np.array([.25,1/64,0]))
        f=np.outer(file.target,np.sqrt([1/32,15/32,1/2]))
        P,b,_,a,h=initial(file,mix,f,2)
        word=file.target[None,:]/4
        L=limit(b/8)
        _,second,_,_,_=product(file,mix,a,h,word,L)
        for q,r in ((128,1),(64,2),(32,4),(16,8)):
            first=asymmetric(P,q,r)
            assert first*second>=b/(4096*64)
            print("two flags",side,"early",2*q+L-1,2*r+L-1,
                  "first",round(first,8),"net",round(first*second,8))


if __name__=="__main__":
    for side in (0,1):
        easy(side)
        for k in (1,3,5,6):
            signed(side,k)
        missing_phase(side,4,16)
    histories()
    unpromised()
