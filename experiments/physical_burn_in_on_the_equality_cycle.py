"""Exact cycle envelope controls and a bounded bridge-weight test of the physical lift."""
from fractions import Fraction as F
from itertools import product
from math import comb

from equality_cycle_cluster_burn_in import advance, count_kernel


def source_envelopes():
    checked = 0
    for n, t in product(range(3, 11), (F(1,7), F(1,3), F(4,5))):
        transitions = count_kernel(n,t)
        counts = list(transitions)
        p, alpha = t/(1+t), (1-t)/2
        target = {j: 2*comb(n,j)*t**j/((1+t)**n+(1-t)**n) for j in counts}
        q = {j: F(j==0) for j in counts}
        for s in range(1,7):
            q = advance(q,transitions)
            u = p*(1-alpha**s)
            proxy = {j: target[j]/(2*comb(n,j)*u**j*(1-u)**(n-j)) for j in counts}
            last = counts[-1]
            assert max(proxy.values()) == proxy[last]
            assert proxy[last] == (1-alpha**s)**(-last)*(1+t*alpha**s)**(last-n)/(1+(1-2*p)**n)
            eps = ((1-t)/(1-t/2))**n/2
            eta = (1-t/2)**n
            envelope = max(target[j]/q[j] for j in counts)
            assert proxy[last]/(1+eta)**(s-1) <= envelope <= proxy[last]/(1-eps)**s
            checked += 1
    return checked


def lift_control():
    # Three source sites, six clause gates, nine selectors and nine rewards.
    # U in [1,3/2] is a synthetic, nonconstant integrated bridge multiplier.
    # Other private bits integrate out exactly since U sees only the first gate.
    n, N, J, lam = 3, 9, 12, F(1,4)
    t, A, L = 2*lam/(1+lam**2), (1+lam)*(1+lam**2), F(3,2)
    H = [(1+lam)**(N+n)*A**n, 2**N*A**n*((1+t)**n+(1-t)**n)]
    h0, h1 = (v/sum(H) for v in H)
    assert H[0]/H[1] < ((1+lam)/2)**N
    edges = []
    for i,j in product(range(3),repeat=2):
        for u,v in ((i+2*j,j),(i+2*j+1,j),(i,j+2*i),(i,j+2*i+1)):
            edges.append((3*i+j,3*(u%3)+v%3))
    states = []
    homogeneous = [0,0]
    spins = list(product(range(2),repeat=n))
    for sel in product(range(2),repeat=N):
        ones = sum(sel)
        cut = sum(sel[a]!=sel[b] for a,b in edges)
        for x in spins:
            power = J*cut + sum(bit for bit,b in zip(x,sel) if not b)
            mass = lam**power * 2**ones * (1+lam)**(N-ones)
            seed_weights = None
            for i in range(n):
                y = x[(i+1)%n]
                for j,(u,v) in enumerate(((1-x[i],y),(x[i],1-y))):
                    b = sel[n+2*i+j]
                    weights = [lam**(int(z!=b*(1-u))+int(z==1 and v==0)) for z in (0,1)]
                    mass *= sum(weights)
                    if i==j==0:
                        seed_weights = [w/sum(weights) for w in weights]
            if ones in (0,N):
                homogeneous[ones==N] += mass
            for z,conditional in enumerate(seed_weights):
                U = 1+F(z*(sel[0]!=x[0]),2)
                states.append((ones,x,mass*conditional*U,conditional))
    assert homogeneous == H
    norm = sum(entry[2] for entry in states)
    wall = {x: sum(x[i]!=x[(i+1)%n] for i in range(n)) for x in spins}
    active = {x: A**n*2**N*t**wall[x]/H[1] for x in spins}
    passive = {x: lam**sum(x)/(1+lam)**n for x in spins}
    transitions = count_kernel(n,t)
    counts = {j: F(j==0) for j in transitions}
    checks = 0
    for s in (1,2):
        counts = advance(counts,transitions)
        q1 = {x: counts[j]/(2*comb(n,j)) for x,j in wall.items()}
        assert min(q1.values()) >= (t/2)**n
        Cs = sum(active[x]**2/q1[x] for x in spins)
        Ds = max(active[x]/q1[x] for x in spins)
        for r, beta in product((F(1,N),F(1,N*N)), (F(1,2),h1)):
            R, delta = (1+r)**N, r**N*(2/t)**n
            assert sum(H) <= norm <= L*R*sum(H)
            proposal = {(ones,x): (beta*r**(N-ones)*q1[x]+(1-beta)*r**ones*passive[x])/R
                        for ones in range(N+1) for x in spins}
            C, D, prob = 0, 0, 0
            for ones,x,weight,c in states:
                q = proposal[ones,x]*c
                target = weight/norm
                C += target**2/q
                D = max(D,target/q)
                prob += q
            assert prob == 1
            assert h1**2*Cs/(L**2*R*(beta+(1-beta)*delta)) <= C
            assert C <= L**2*R**2*(h1**2*Cs/beta+h0**2/(1-beta))
            assert h1*Ds/(L*(beta+(1-beta)*delta)) <= D
            assert D <= L*R*max(h1*Ds/beta,h0/(1-beta))
            checks += 1
    return len(states), checks


if __name__ == '__main__':
    atoms, checks = lift_control()
    print(f"{source_envelopes()} source envelope comparisons; {atoms} reduced physical atoms,"
          f" {checks} full enumeration comparisons for both costs.")
