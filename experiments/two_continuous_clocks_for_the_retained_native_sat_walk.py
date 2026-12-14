"""Spectral edge control and full arc mass for measured SAT powers.

Compare with the direct arc recursion on the two 61-site numbered
inputs. Tensoring those 61-site cells calibrates a local comparison.
The asymptotic theorem for genuine restrictions uses a different bound.
"""
from fractions import Fraction as F
from math import sqrt, pi, comb
import numpy as np

from fresh_walk_work_and_classical_native_sat_passage import (
    HOT, COLD, matrices, probabilities, RATE
)
from the_uniform_walk_on_four_received_syndromes import sectors


def edge():
    h,c = float(HOT),float(COLD)
    # Clear the subtraction by rationalizing first.
    z = (h-c)**2/((sqrt(h)+sqrt(c))**2*(1+c)*(1+h))
    lower = (HOT-COLD)**2/((4*HOT)*(1+HOT)**2)
    assert F(1,10**8)<lower<z
    print('hot, cold, isolated excited mass, rational lower',h,c,z,float(lower))
    for w in (h,c):
        g = np.sqrt([1.,w])/sqrt(1+w)
        M = np.eye(2)-np.outer(g,g)
        for phase in (0,pi/4,pi):
            u = np.sqrt([1.,h])/sqrt(1+h)*[1.,np.exp(1j*phase)]
            p = np.linalg.norm(M@u)**2
            check = ((sqrt(h)-sqrt(w))**2+4*sqrt(h*w)*np.sin(phase/2)**2)/((1+w)*(1+h))
            assert abs(p-check)<1e-13 and abs(np.vdot(u,M@u)-p)<1e-13
            if w==c:
                assert p+1e-20>=z


def joint(pop,weights):
    # Multinomial law of all other cell energies in a spectral basis.
    rows=[]
    for i in range(pop+1):
        for j in range(pop+1-i):
            for k in range(pop+1-i-j):
                l=pop-i-j-k
                rows.append((i,j,k,l,comb(pop,i)*comb(pop-i,j)*comb(pop-i-j,k)))
    z=np.array(rows,dtype=float)
    pr=z[:,4]*(weights**z[:,:4]).prod(axis=1)
    assert abs(pr.sum()-1)<1e-11
    return z[:,:4],pr


def compare(copies,K,u,scale=1):
    # K is the local *lazy* site chain on four measured sectors. Spectral
    # site amplitudes are in the orthonormal sector basis.
    D=np.sqrt(K*K.T)
    H=122*(np.eye(4)-D)
    E,V=np.linalg.eigh(H)
    assert abs(E[0])<1e-11 and E[1]>1e-10
    E[0]=0
    g=V.T@u
    first=(abs(g)**2)@E
    var=(abs(g)**2)@(E-first)**2
    tau=scale/(2*np.sqrt((first/61)*(1-first/244)))
    ct=np.array([abs(V@(g*np.exp(1j*h*tau*E)))**2 for h in (-1,1)])
    counts,law=joint(copies-1,abs(g)**2)
    n=61*copies
    t=scale*n
    w=(counts@E)[:,None]+E
    angle=2*np.arcsin(np.sqrt(w/(4*n)))
    # (T a + ST b) = T cos + (ST-T D) b. At zero the second term vanishes.
    c=np.cos(angle*t)*g
    b=np.sin(angle*t)/np.where(w==0,1.,np.sin(angle))*g
    a=c-(1-w/(2*n))*b
    # Sum out other cells first. On the two arcs the cross term has
    # coefficient <T i|O S T j> = <i|O|j> lambda_j.
    # <ST i|O ST j> uses the site observable averaged over one step.
    probs=[]
    for k in range(4):
        A=np.outer(V[k],V[k])
        R=V.T@np.diag(K[:,k]-np.eye(4)[:,k])@V/copies
        term=np.einsum('wi,ij,wj->w',c.conj(),A,c)
        term+=np.einsum('wi,ij,wj->w',b.conj(),R+A,b)
        term-=np.einsum('wi,ij,wj->w',(c-a).conj(),A,c-a)
        probs.append(law@term.real)
    p=np.array(probs)
    assert min(p)>-1e-9 and abs(sum(p)-1)<1e-9
    if copies==1:
        a,b=u,np.zeros(4)
        for _ in range(t):
            a,b=-b,a+2*D@b
        actual=(abs(a[:,None]*np.sqrt(K)+b[None,:]*np.sqrt(K.T))**2).sum(axis=1)
        assert np.max(abs(p-actual))<1e-9
    return first,var,p,ct


def run():
    edge()
    for decorated in (False,True):
        assert np.max(abs(sectors(decorated)-np.array(RATE,dtype=float)))<1e-15
    for j in (0,31):
        lamps=np.array([j,j+1,63-j,64-j])
        u=np.sqrt(np.array(probabilities(HOT,j),float))*np.exp(1j*pi/4*lamps)
        for endpoint in (HOT,COLD):
            K=np.array(matrices(probabilities(endpoint,j))[0],float)
            for b in (1,8,32,96):
                mean,var,p,ct=compare(b,K,u)
                print('damage, colder, cells, mean, variance, first, both, discrepancy',
                      j,endpoint!=HOT,b,mean,var,p[0],*ct[:,0],max(abs(p-ct.mean(axis=0))))
                if b==1:
                    # Quote the change relative to direct via the exact
                    # two-bin rate difference, avoiding float cancellation.
                    diff=F(RATE[0]-RATE[2])
                    step=(p[:2].sum()-sum(abs(u[:2])**2))*float(diff)
                    assert abs(step)<=float(diff)
                    if j:
                        print('change in native probability',step)
                    else:
                        print('native change smaller than reporting precision')


if __name__=='__main__':
    run()
