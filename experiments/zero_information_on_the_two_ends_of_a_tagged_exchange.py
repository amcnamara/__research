"""Try to switch two cheapest cuts on the same physical signed word.

All support tests below use unnormalized integer entries. They also test
the restriction to a smaller set of words when the long side sends.
"""
from collections import Counter
import numpy as np
from sidon_interfaces import multiply

K=4


def cubic(bits,poly,mask):
    def mul(a,b):
        return multiply(a,b,bits,poly)
    # A full nonzero orbit certifies this polynomial basis.
    t=1
    orbit=set()
    for _ in range(2**bits-1):
        orbit.add(t)
        t=mul(t,2)
    assert t==1 and len(orbit)==2**bits-1
    signs=[]
    for x in range(2**(bits-1),2**bits):
        signs.append((-1)**((mul(x,mul(x,x))&mask).bit_count()))
    return signs


def ledger(bits,poly,mask):
    signs=cubic(bits,poly,mask)
    h=bits-1
    messages=[Counter() for _ in range(h-1)]
    row=[sum((signs[(1<<i)+(1<<j)]*signs[1<<i]*signs[1<<j]*signs[0]<0)<<j
             for j in range(i+1,h)) for i in range(h)]
    for x,target in enumerate(signs):
        output=signs[0]
        msg=0
        for i in range(h):
            bit=(x>>i)&1
            if bit:
                output*=signs[1<<i]*signs[0]*(-1)**((msg>>i)&1)
            msg=(msg&~(1<<i))^(row[i] if bit else 0)
            if i<h-1:
                messages[i][msg]+=1
        assert msg==0 and output==target
    ranks=[len(c).bit_length()-1 for c in messages]
    for r,c in zip(ranks,messages):
        assert len(c)==1<<r and set(c.values())=={1<<(h-r)}
    print("degree, polynomial, mask, ranks",bits,poly,mask,ranks)
    print("actions, register, independent minima",
          sum(ranks)/2,2*(h-1),sum(min(r,4) for r in ranks)/2)
    return signs,ranks


def add(d,key,value):
    d[key]=d.get(key,0)+value
    if not d[key]:
        del d[key]


def support(S,cut,to_right):
    """Only the sender flag closest to the cut varies. All others zero.

    A sender port is (word label, payload basis index), as is a receiver port.
    The local word label contains its tag. On the left it includes the pad.
    A ray is a sparse rectangular coefficient matrix on these two ports.
    """
    def payload(tag,u=0):
        return (0,u,tag)
    if to_right:
        alpha=[(bit<<(cut-1),pad,tag) for bit in (0,1)
               for pad in (0,1) for tag in (0,1)]
    else:
        alpha=[(bit<<cut,0,tag) for bit in (0,1) for tag in (0,1)]
    def requested(a,b):
        return S[a[0]^b[0]]*(-1)**(a[1]^b[1]^a[2]^b[2])
    def partner(a):
        b=payload(int(requested(a,payload(0))==-1))
        assert requested(a,b)==1
        return b

    def supported(ray):
        for ((a,i),(b,j)),t in ray.items():
            assert ray[(a,j),(b,i)]==t*requested(a,b)
        return ray

    def block(pairs,uv):
        # Take one receiver matrix element of a signed sum of outer products.
        # The receiver marginal difference must vanish before the message.
        trace={}
        cells={}
        for sign,P,Q in pairs:
            for (x,u),p in P.items():
                for (y,v),q in Q.items():
                    if x==y:
                        add(trace,(u,v),sign*p*q)
                    if (u,v)==uv:
                        add(cells,(x,y),sign*p*q)
        assert not trace
        return cells

    def unit(x):
        a,i=x
        b=partner(a)
        return supported({(x,(b,i)):1}),(b,i)
    ports=[(a,i) for a in alpha for i in range(K)]
    # Distinct ports, even when their classical words and tags disagree.
    off=set()
    for x in ports:
        p,u=unit(x)
        for y in ports:
            if x==y:
                continue
            q,v=unit(y)
            assert block([(1,p,q)],(u,v))=={(x,y):1}
            off.add((x,y))
    links=[]
    for a in alpha:
        b=partner(a)
        for i in range(1,K):
            def pair(s):
                return supported({((a,j),(b,k)):s**(int(j==i)+int(k==i))
                                  for j in (0,i) for k in (0,i)})
            C=block([(1,pair(1),pair(-1))],((b,0),(b,0)))
            # Every off-diagonal coefficient already has a unit test.
            C={k:v for k,v in C.items() if k not in off}
            x,y=(a,0),(a,i)
            assert C=={(x,x):1,(y,y):-1}
            links.append((x,y))

    b=payload(0)
    def exchange(a):
        return supported({((a,0),(b,1)):1,((a,1),(b,0)):requested(a,b)})
    for a in alpha[1:]:
        P,Q=exchange(a),exchange(alpha[0])
        C=block([(1,P,P),(-1,Q,Q)],((b,1),(b,1)))
        x,y=(a,0),(alpha[0],0)
        assert C=={(x,x):1,(y,y):-1}
        links.append((x,y))
    seen={ports[0]}
    for _ in range(3):
        for x,y in links:
            if x in seen or y in seen:
                seen.update((x,y))
    assert len(seen)==len(ports)
    assert len(off)+len(links)==len(ports)**2-1
    print("cut, direction, tested sender dimension, constraints",
          cut,"LR" if to_right else "RL",len(ports),len(off)+len(links))


def memory():
    """Use the literal two endpoint densities and both delivery orders."""
    E=2*K
    I=np.eye(E**2,dtype=int)
    W=np.zeros_like(I)
    for i in range(E):
        for j in range(E):
            W[i*E+j,(i//K*K+j%K)*E+j//K*K+i%K]=(-1)**(i//K+j//K)
    assert np.array_equal(W@W,I)
    for b in (-1,1):
        X=I+b*W
        assert np.array_equal(X@X,2*X) and X.trace()==E**2
        assert np.linalg.matrix_rank(X)==E**2//2
        Y=X.reshape(2,K,2,K,2,K,2,K)
        # Tracing either tag removes the exchange term exactly. The
        # outgoing payload costs n conditioned on either remaining side.
        for a in (0,2):
            Z=Y.trace(axis1=a,axis2=a+4).reshape(E*K,E*K)
            assert np.array_equal(Z,2*np.eye(E*K))
        # Changing the physical law is detectable by an actual exchange,
        # though each proper marginal is unchanged.
        assert (X@W).trace()==b*E**2 and (I@W).trace()==0
    print("both memories, rank 32, both tags, payload fees 2+2 before halving")


if __name__=="__main__":
    memory()
    ledger(11,2053,6)
    ledger(13,8219,3895)
    S,r=ledger(13,8275,641)
    assert r==[0,1,2,3,4,5,4,3,2,1,0]
    for cut in (1,6,11):
        for right in (False,True):
            support(S,cut,right)
