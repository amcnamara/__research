"""Full attempt with a public, a private, or a mask-dependent herald."""

from math import sqrt
from fractions import Fraction
import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes,signs
from swapping_the_two_halves_of_a_quantum_xor_question import entropy


def cmi(psi,recv,msg=3):
    return (entropy(psi,recv+(msg,))+entropy(psi,recv+(6,))-
            entropy(psi,recv)-entropy(psi,recv+(6,msg)))/2


def branches(sign,cut,g,t,copy,only_success):
    # Local flag, prefix, coin, message, suffix, remote flag, full reference.
    dim = 1 << cut
    tmp = np.zeros((2,dim,2,1+dim,8//dim,2,8))
    p = np.mean(g)
    for w in range(8):
        u,v = w%dim,w//dim
        if not only_success:
            tmp[0,u,0,0,v,0,w] = sqrt((1-g[w])/8)
        tmp[1,u,0,0,v,int(copy),w] = sqrt(g[w]/8*(1-t))
        tmp[1,u,1,1+u,v,int(copy),w] = sqrt(g[w]/8*t)
    if only_success:
        tmp /= sqrt(p)
    return tmp


def execute(sign,cut,g,t,copy,only_success=False):
    psi = branches(sign,cut,g,t,copy,only_success)
    assert abs(np.vdot(psi,psi)-1)<1.e-12
    # Cost of the optional flag announcement, assessed before preparing the coin.
    pre = branches(sign,cut,g,0.,copy,only_success)
    early = cmi(pre,(4,),msg=5)
    if not copy or only_success:
        assert abs(early)<1.e-12
    first = cmi(psi,(4,5))
    for j in range(1,1+(1<<cut)):
        for v in range(8>>cut):
            psi[:,:,:,j,v] *= sign[j-1+(v<<cut)]
    second = cmi(psi,(0,1,2))
    # Uncompute the message. Retain all flags while taking the sign response.
    for u in range(1<<cut):
        psi[:,u,1,[0,u+1]] = psi[:,u,1,[u+1,0]]
    assert np.max(abs(psi[:,:,:,1:]))<1.e-12
    yes = psi[1]
    p = np.vdot(yes,yes).real
    b = np.vdot(yes,yes[:,::-1]*sign).real
    assert abs(b-2*sqrt(t*(1-t))*p)<1.e-12
    # A comparison contraction drops the active coin component. It has
    # zero signed response, less accepted mass, and attains the angle price.
    flat = psi.copy()
    flat[1,:,1] = 0
    fit = flat[1]
    assert abs(np.vdot(fit,fit).real-p*(1-t))<1.e-12
    assert abs(np.vdot(fit,fit[:,::-1]*sign)) < 1.e-12
    err = np.vdot(flat-psi,flat-psi).real
    assert abs(err-p*t)<1.e-12
    return np.array([early,first,second,p,b])


def trial(gates,t):
    data = np.zeros((3,5))
    for a,sign in enumerate(signs(8)[:,cubes(3)]):
        for cut in (1,2):
            g = gates[a]
            assert np.array_equal(g[:2].tolist()*4,g)
            both = execute(sign,cut,g,t,True)
            private = execute(sign,cut,g,t,False)
            conditioned = execute(sign,cut,g,t,True,True)
            assert np.max(abs(both[1:]-both[3]*conditioned[1:]))<1.e-11
            assert np.max(abs(private[3:]-both[3:]))<1.e-11
            data += np.array([both,private,both[3]*conditioned])/8
    p,b = data[0,3:]/2
    assert abs(p-np.mean(gates))<1.e-12
    return p,b/p,data



def false_accepts():
    # The public mask can affect both the probability of a reply and
    # which sign the sender returns. No second selection follows acceptance.
    p=b=unweighted=wrong=0.
    for a,sign in enumerate(signs(8)[:,cubes(3)]):
        polarity = (-1)**a.bit_count()
        g = np.full(8,1/8 if polarity==1 else 1/32)
        _,_,_,mass,raw = execute(sign,1,g,.1,True)
        p += mass/8
        b += polarity*raw/8
        wrong += (mass-polarity*raw)/16
        unweighted += polarity*raw/(8*mass)
    assert abs(unweighted)<1e-12 and abs(b/p-.36)<1e-12
    assert abs(p-5/64)<1.e-12 and abs(wrong-1/40)<1.e-12
    print("opposite readings",p,b/p,"false mass %.7g"%wrong)

    # Start the coherent interaction only on the agreed flag. On a false
    # detection on the other branch the first coin produces a fair sign.
    for q in (0.,1/63,1/7,1.):
        total = target = 0.
        for sign in signs(8)[:,cubes(3)]:
            g = np.full(8,1/64)
            z = branches(sign,1,g,.1,True,False)
            # Return and uncompute. Correctness phases are tested on R.
            for u,v in np.ndindex(2,4):
                z[1,u,1,1+u,v] *= sign[u+2*v]
                z[1,u,1,[0,1+u],v] = z[1,u,1,[1+u,0],v]
            z[0] *= sqrt(q)
            total += np.vdot(z,z).real/8
            target += np.vdot(z,z[:,:,::-1]*sign).real/8
        assert abs(total-(1+63*q)/64)<1.e-12 and abs(target-.6/64)<1.e-12
        print("false detection %.8g rate %.8g bias %.8g scaled price %.10g"%
              (q,total,target/total,target**2/total))


def angular():
    """No assumed comparison success. Include both equality endpoints."""
    checks = 0
    for p in (1.,2.**-12,2.**-100):
        for b in range(33):
            beta = b/32
            a,bad = sqrt(p*(1+beta)/2),sqrt(p*(1-beta)/2)
            c = (a+bad)/2
            exact = p*(1-sqrt(1-beta**2))/2
            assert abs((a-c)**2+(bad-c)**2-exact)<p*1.e-12
            for j in range(0,int(beta*16)+1):
                gamma = j/16
                q = beta-gamma
                for wrong in np.arange(17)/16*sqrt(p):
                    right = min(a,sqrt(p*gamma+wrong**2))
                    assert (a-right)**2+(bad-wrong)**2+p*1.e-12>=p*(1-sqrt(1-q*q))/2
                    checks += 1
    print("angular tests",checks)


def veto(bits):
    """The global judge selects only correct constant replies."""
    d = 1<<bits
    l = bits//2
    S = signs(d)[:,cubes(bits)].reshape(d,-1,1<<l).transpose(0,2,1)
    F = (S+1)/2
    assert np.array_equal(S*F,F)
    assert F.mean()==(1+1/d)/2
    # For each mask test the normalized pairing certificate for the
    # factorization lower bound, plus a matching exact phase factorization.
    sq_lo = sq_hi = sq_sign = sq_inv = 0.
    for A,M in zip(S,F):
        X = A*A[:,0,None]
        U,ids = np.unique(X,axis=0,return_inverse=True)
        rank = len(U)
        assert rank.bit_count()==1
        assert np.array_equal(U@U.T,np.eye(rank)*A.shape[1])
        left = np.eye(rank)[ids]*A[:,0,None]
        right = U.T
        assert np.array_equal(left@right.T,A)
        exact = np.max(np.linalg.norm(left,axis=1))*np.max(np.linalg.norm(right,axis=1))
        norm = np.linalg.norm(A,ord=2)/sqrt(d)
        assert abs(norm*exact-1)<1.e-11
        lower = np.mean(A*M)/norm
        upper = (1+exact)/2
        assert exact/2<=lower+1.e-12 and lower<=upper+1.e-12
        sq_lo += lower**2/d
        sq_hi += upper**2/d
        sq_sign += exact**2/d
        sq_inv += 1/(d*rank)
    assert sq_inv<=2/(1<<l)
    assert 2**(l-3)<=sq_lo+1.e-12 and sq_hi<=(1+sqrt(2**l))**2/4+1.e-12
    print("global verifier",d,"masks, success",F.mean(),
          "RMS interval %.8f %.8f full sign %.8f"%(sqrt(sq_lo),sqrt(sq_hi),sqrt(sq_sign)))


def benchmark():
    h = 4097
    p = Fraction(1,4096)
    t = Fraction(1,1+h*h)
    beta = 2*h*t
    assert p*beta/2>Fraction(1,2**25)
    lsum = sum(l-51 for l in (min(j,h-j) for j in range(1,h)) if l>=111)
    lower = p*beta**2*lsum/1216
    upper = p*(h-1)*(h+26)*t/2
    assert 2**26*t>3
    print("width",h,"sum",lsum,"price",lower,
          "per attempt %.10g per success %.10g naive %.10g upper %.10g"%
          (float(lower),float(lower/p),float(p*lower),float(upper)))


def main():
    for rates in [np.full((8,8),1/64),np.tile([.25,.75],(8,4)),
                  np.array([([1/32,1/8] if a.bit_count()%2 else [0,1/4])*4 for a in range(8)])]:
        p,b,data = trial(rates,.1)
        c = data[0,:3].sum()
        h = data[1,:3].sum()
        print("rate %.8g bias %.8g announced %.12g prior %.12g hidden %.12g"
              %(p,b,c,data[0,0],h))
        assert abs(data[0,1:3].sum()-data[2,1:3].sum())<1.e-12
        assert abs(data[1,1:3].sum()-data[2,1:3].sum())>1.e-5


if __name__ == "__main__":
    main()
    angular()
    false_accepts()
    for b in (3,5,7,9):
        veto(b)
    benchmark()
