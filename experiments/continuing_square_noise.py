"""Continuation checks for a single physical binary-noise reporter."""
import cmath
from fractions import Fraction as Q
from itertools import product
from math import comb, pi

from conditioned_square_noise import physical_instance, syndrome_words


def kernel(rho):
    return (1+rho**4)/(2*rho**2)


def enumerate_chain(K, source_one, strength, length):
    score = [Q(0),Q(0)]
    for word in product((0,1),repeat=length+1):
        hits=sum(a==b for a,b in zip(word,word[1:]))
        prior=source_one if word[0] else 1-source_one
        score[word[-1]]+=prior*K**(strength*hits)
    return score[1]/sum(score)


def transfer_controls():
    for rho in (Q(1,2),Q(7,8),Q(1),Q(4,3)):
        K=kernel(rho)
        for R,L,u in product((1,3),(1,2,5),(Q(0),Q(2,7),Q(1))):
            A=(K**R-1)/(K**R+1)
            assert enumerate_chain(K,u,R,L)==(1+(2*u-1)*A**L)/2
    # Two guarded sources F(x)=false and F(x)=x, including actual soft excitations.
    K,q,L=Q(17,8),3,9
    R=q+(L-1).bit_length()+4
    for sat in (0,1):
        score=[Q(0),Q(0)]
        for x,y,t in product((0,1),product((0,1),repeat=q),(0,1)):
            penalty=(1-t)*(x+sum(y))+t*(1-sat*x)
            score[t]+=K**(-(q+3+q+4)*penalty)
        raw=enumerate_chain(K,score[1]/sum(score),R,L)
        if sat:
            assert raw >= 1-Q(1,2**q)-Q(1,2**(q+3))
        else:
            assert raw <= Q(1,2**(q+3))


def eval_poly(polynomial,x):
    total=Q(0)
    for coefficient in reversed(polynomial):
        total=total*x+coefficient
    return total


def shifted(poly):
    return [sum(comb(j,i)*c for j,c in enumerate(poly) if j>=i) for i in range(len(poly))]


def exact_jet(num,den,order):
    p,b=shifted(num),shifted(den)
    jet=[]
    for i in range(order+1):
        v=p[i] if i<len(p) else 0
        jet.append(Q(v-sum(b[j]*jet[i-j] for j in range(1,min(i,len(b)-1)+1)),b[0]))
    return jet


def linear_solution(rows,width):
    matrix=[[Q(x) for x in row] for row in rows]
    pivots=[]
    for j in range(width):
        k=len(pivots)
        pivot=next((i for i in range(k,len(matrix)) if matrix[i][j]),None)
        if pivot is None:
            continue
        matrix[k],matrix[pivot]=matrix[pivot],matrix[k]
        s=matrix[k][j]
        matrix[k]=[c/s for c in matrix[k]]
        for i,row in enumerate(matrix):
            if i!=k and row[j]:
                matrix[i]=[c-row[j]*a for c,a in zip(row,matrix[k])]
        pivots.append(j)
    assert all(not row[-1] for row in matrix[len(pivots):])
    result=[Q(0)]*width
    for i,j in enumerate(pivots):
        result[j]=matrix[i][-1]
    return result


def reconstruct(num,den):
    n=len(den)-1
    D=sum(den)
    # A tighter bit budget than the theorem's uniform b, from the same displayed bound.
    b=(2*n+1)*((4*n).bit_length()+D.bit_length())+8
    x=-Q(1,1<<b)
    exact=eval_poly(num,1+x)/eval_poly(den,1+x)
    scale=1<<((2*n+1)*b)
    remainder=Q(round(exact*scale),scale)
    recovered=[]
    for j in range(2*n+1):
        lattice=D**(j+1)
        c=Q(round(remainder*lattice),lattice)
        recovered.append(c)
        remainder=(remainder-c)/x
    assert recovered==exact_jet(num,den,2*n)

    rows=[[recovered[k-j] for j in range(1,n+1)]+[-recovered[k]]
          for k in range(n+1,2*n+1)]
    q=[Q(1)]+linear_solution(rows,n)
    p=[sum(q[j]*recovered[k-j] for j in range(k+1)) for k in range(n+1)]
    # Verify the cross-product identity coefficient by coefficient.
    a,b=shifted(num),shifted(den)
    def coefficient(f,g,k):
        return sum(f[i]*g[k-i] for i in range(max(0,k-n),min(n,k)+1))
    assert all(coefficient(p,b,k)==coefficient(q,a,k) for k in range(2*n+1))
    return n,D


def physical_control():
    # Exterior reporter strand 0, unary source strand 1, idle spare strand 2.
    # Exactly one equality bond and one signed unary, realized with separate squares.
    curves=[]
    for direction in (0,1):
        rewards={(0,1):[(0,0),(1,1)],(1,2):[(direction,0),(direction,1)]}
        _,edges,checks,_,query=physical_instance(3,rewards)
        n=len(edges)
        numer=[0]*(n+1)
        denom=[0]*(n+1)
        for word in syndrome_words(checks,n):
            k=word.bit_count()
            denom[k]+=1
            numer[k]+=(word>>query)&1
        jets=exact_jet(numer,denom,6)
        assert jets[:4]==[Q(1,2),0,0,0] and jets[4]!=0
        for rho in (Q(1,2),Q(4,5),Q(9,8)):
            exact=eval_poly(numer,rho)/eval_poly(denom,rho)
            K=kernel(rho)
            A=(K-1)/(K+1)
            assert exact==(1+(-1 if direction==0 else 1)*A**2)/2
        curves.append(jets)
    assert curves[0][4]==-curves[1][4]
    return reconstruct(numer,denom)


def poles():
    for R in (4,16,256,4096):
        u=cmath.acosh(cmath.exp(1j*pi/R))
        p=1/(1+cmath.exp(-u/2))
        rho=p/(1-p)
        val=kernel(rho)**R
        assert abs(val+1)<1e-10 and abs(val-1)>1.99
        if R==4096:
            assert abs((p-.5)/cmath.sqrt(1j*pi/(32*R))-1)<.001


if __name__=='__main__':
    transfer_controls()
    n,D=physical_control()
    poles()
    print(f'Balanced physical graph: {n} edges, {D} compatible words. Opposite unary jets agree through order 3 and split at 4.')
    print(f'One rounded near-uniform observation recovered all {2*n+1} coefficients and the complete rational marginal.')
    print('Exact guarded chain bounds and four complex pole locations passed.')
