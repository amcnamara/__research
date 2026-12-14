"""A compressed literal test for the two-call price plus dense clock checks."""

from collections import Counter
from math import comb
from itertools import product
from fractions import Fraction as F
import numpy as np

from fresh_walk_work_and_classical_native_sat_passage import HOT, COLD


def bank(pairs):
    a = Counter({(0,0):1})
    for _ in range(pairs):
        b = Counter()
        for (k,j),n in a.items():
            for v,w in product((0,1), repeat=2):
                b[k+int(v==w==0),j^v^w] += n
        a = b
    return a


def sharp():
    # One first unordered pair in every position. For its two indices i,j
    # print each EVEN literal mask with multiplicity 24-(-1)^(v_i+v_j).
    # Every pivot requests even sign parity, hence ODD site parity.
    P = 24*comb(60,2)*2**59
    ways = Counter()
    weighted = Counter()
    left,right = bank(14),bank(15)
    for (a,b),((k,s),c),((h,t),d) in product(product((0,1),repeat=2),
                                              left.items(),right.items()):
        j = a^b^s^t
        cost = min(h,k+int(a==b==0))
        for flip in (0,1):
            weight = (24-(-1)**(flip^a^b))*c*d
            ways[j,flip] += weight
            weighted[j,flip] += weight*cost
    assert set(ways.values())=={24*2**59}
    # Check the sign table against both parities by literal convolution.
    all_cost = []
    for k in range(61):
        mixed = k*(60-k)
        bad = (comb(60,2)-mixed)*weighted[k%2,0]+mixed*weighted[k%2,1]
        all_cost.append(bad)
    assert [i for i,v in enumerate(all_cost) if 16*v < 45*P]==[0,60]
    assert min(all_cost[1:-1])==all_cost[1]
    print('compressed P, cutoff, both passing and closest failing totals',
          P,45*P//16,all_cost[0],all_cost[1])
    print('normalized cost at 0,1',float(F(all_cost[0],P)),float(F(all_cost[1],P)))
    print('parity means and first-pair Fourier coefficients',
          [(F(weighted[j,1]+weighted[j,0],2*ways[j,0]),
            F(weighted[j,1]-weighted[j,0],2**60)) for j in (0,1)])

    # Exactly 63 selected rows, no pruning. The no-noise event has constant
    # probability, and the 31-damage comparison still gives a legal sampler.
    for w,damage in product((HOT,COLD),(0,31)):
        a = F(1,1+w**(63-2*damage))
        base = (1-a)/2**58
        # Root the reverse path at either accepted word. A neighbor has
        # one of sixty single-bit flips back to this specific word.
        hold = 2*a-1
        moved = 3-2*(1-a)/60
        gain = (1-a/2)*hold**2+a/2*moved**2
        assert 1<gain<5
        if damage==0:
            assert gain > 5-F(1,10**100)
        aggregate = (1+gain)/2
        # A dephased state has independent diagonal inputs. Sum the return
        # probabilities from each first neighbor after the initial swap.
        def refl(q,square):
            return 1-4*q+4*square
        here = (1-a/2)**2+60*(a/120)**2
        neighbor = (1-(1-a)/2)**2+60*((1-a)/120)**2
        diag = (1-a/2)*refl(1-a/2,here)+a/2*refl((1-a)/120,neighbor)
        assert 0<diag<5
        assert gain>diag
        print("weight, wrong signs, stationary pass, deficits from 5 pure/diagonal, aggregate",
              float(w),damage,float(base),float(5-gain),float(5-diag),float(aggregate))


def clock(t):
    # q_0=0, q_1=1, q_{t+1}(z)=(1+z)q_t(z)-q_{t-1}(z).
    v,u = [0]*(t+1), [1]+[0]*t
    for _ in range(1,t):
        v,u = u,[z+(u[i-1] if i else 0)-v[i] for i,z in enumerate(u)]
    pos = [abs(a-b) for a,b in zip(u,v)]
    norm = sum(map(abs,u))+sum(map(abs,v))
    return [F(sum(pos)*pos[i]+norm*(abs(v[i])+(abs(u[i-1]) if i else 0)),2)
            for i in range(t+1)]


def matrix(poly,B):
    n=len(B)
    K = np.zeros_like(B)
    for a in reversed(poly):
        K=K@B+float(a)*np.eye(n)
    return K


def kernel(graph,w):
    n=len(graph)
    bits=n.bit_length()-1
    amp = float(w)**np.asarray(graph)
    B = np.zeros((n,n))
    for x in range(n):
        for i in range(bits):
            y=x^(1<<i)
            B[x,y] = amp[y]/((amp[x]+amp[y])*bits)
        B[x,x] = 1-B[x].sum()
    return B


def arc_matrix(B,t):
    # Load using an xor displacement as the work index.
    n=len(B)
    P=(B+np.eye(n))/2
    x,y=np.indices((n,n))
    q=np.sqrt(P[x,x^y])
    J=q[:,:,None]*np.eye(n)[:,None,:]
    phi=J
    for _ in range(t):
        reflected=2*q[:,:,None]*(q[:,:,None]*phi).sum(axis=1)[:,None,:]-phi
        phi=reflected[x^y,y]
    phi=phi.reshape(n*n,n)
    assert np.max(abs(phi.T@phi-np.eye(n)))<1e-12
    return phi.reshape(n,n,n)


def clocks():
    assert clock(1)==[F(1,2),F(1,2)] and clock(2)==[F(3,2),F(2),F(3,2)]
    print('price through ten', [sum(clock(i)) for i in range(1,11)])
    rng=np.random.default_rng(6326)
    count=0
    paths=0
    for bits in range(1,5):
        n=1<<bits
        for template in range(3):
            rows=[(int(rng.integers(1,n)),int(rng.integers(2))) for _ in range(bits+1)]
            energy=[sum(((k&x).bit_count()%2)^b for k,b in rows) for x in range(n)]
            for w in (HOT,COLD,F(4,5)):
                B=kernel(energy,w)
                for t in range(1,11):
                    op=arc_matrix(B,t)
                    env=matrix(clock(t),B)
                    # Full operator order, no promise on the incoming density.
                    for site in range(n):
                        D = np.diag(env[:,site]) - op[site].T@op[site]
                        assert np.linalg.eigvalsh(D)[0] > -1e-10
                        if t==1:
                            assert np.max(abs(D))<1e-12
                        count+=1
            # Two temperature segments with a control that remains entangled.
            temps = [HOT,COLD]
            lengths = [[1,1,2],[2,1,1,1]]
            h = rng.standard_normal(size=(2*n,3))+1j*rng.standard_normal(size=(2*n,3))
            rho = h@h.conj().T
            rho /= np.trace(rho)
            def diag(state):
                return np.diag(state).real.reshape(2,n)
            p0=diag(rho).sum(axis=0)
            envelope=p0
            for w,L in zip(temps,lengths):
                B=kernel(energy,w)
                envelope=envelope@matrix([1]*(sum(L)+1),B)
                for t in L:
                    op=arc_matrix(B,t)
                    idle=arc_matrix(B,0)
                    G = rng.standard_normal(size=(2,2))+1j*rng.standard_normal(size=(2,2))
                    H=np.kron(np.linalg.qr(G)[0],np.eye(n))
                    rho=H@rho@H.conj().T
                    stay,go=diag(rho)
                    change=np.zeros_like(rho)
                    for i in range(n):
                        gate=np.zeros((2*n,2*n))
                        gate[:n,:n]=idle[:,i,:]
                        gate[n:,n:]=op[:,i,:]
                        change+=gate@rho@gate.T
                    rho=change
                    assert abs(np.trace(rho)-1)<1e-11
                    actual=diag(rho).sum(axis=0)
                    upper=stay+go@matrix(clock(t),B)
                    assert np.max(actual-upper)<1e-11
                    if t==1:
                        assert np.max(abs(actual-upper))<1e-11
                    envelope *= float(sum(clock(t)))
                    paths+=1
            assert np.max(diag(rho).sum(axis=0)-envelope)<1e-11
    print('all-state matrix tests and entangled splits',count,paths)


if __name__ == "__main__":
    sharp()
    clocks()
