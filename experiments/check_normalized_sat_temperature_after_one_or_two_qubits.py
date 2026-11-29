"""Rational noncommuting effects, entangled programs, hot trimming and pre-tilt mixing."""

from fractions import Fraction as F
from itertools import product
from math import log

from normalized_sat_rows_from_private_quantum_messages import endpoint_envelope


def tensor(a,b):
    return tuple(tuple(x*y for x in ar for y in br) for ar in a for br in b)


def square_effects(qubits):
    effects = []
    for v in range(4):
        x = F(3,5)*(-1)**(v&1)
        z = F(4,5)*(-1)**(v>>1)
        effects.append((((1+z)/4,x/4),(x/4,(1-z)/4)))
    if qubits == 1:
        return tuple(effects)
    return tuple(tensor(effects[i>>2],effects[i&3]) for i in range(16))


def multiply(a,b):
    return tuple(tuple(sum(x*b[j][k] for j,x in enumerate(row))
                       for k in range(len(b[0]))) for row in a)


def expectation(state,effect):
    return sum(state[i]*state[j]*v for i,row in enumerate(effect) for j,v in enumerate(row))


def program_vector(qubits, frame):
    # Conjugate by local Pauli X/Z. The two-qubit base is genuinely entangled.
    base = (F(3,5),F(4,5)) if qubits==1 else (F(3,5), F(0), F(0), F(4,5))
    flips = sum(((frame>>(2*j+1))&1)<<j for j in range(qubits))
    signs = sum(((frame>>(2*j))&1)<<j for j in range(qubits))
    return tuple((-1)**((x&signs).bit_count())*base[x^flips] for x in range(len(base)))


def cell_energy(word,k):
    # k free bundle parities relative to the anchor of K_(k+1).
    bits = [0] + [(word>>j)&1 for j in range(k)]
    return sum(b^a for i,a in enumerate(bits) for b in bits[i+1:])


def thermal_controls(qubits):
    dim, outcomes = 1<<qubits, 1<<(2*qubits)
    m = (2*qubits+1)*qubits
    effects = square_effects(qubits)
    assert any(multiply(a,b)!=multiply(b,a) for a,b in product(effects,repeat=2))
    states = [program_vector(qubits,g) for g in range(outcomes)]
    pure = [tuple(expectation(s,e) for e in effects) for s in states]
    assert all(min(v)>=0 and sum(v)==1 for v in pure)
    assert all(pure[g][x]==pure[0][x^g] for g,x in product(range(outcomes),repeat=2))
    assert any(0<abs(sum(a*b for a,b in zip(x,y)))<1 for x,y in product(states,repeat=2))
    changed = tests = 0
    first_shift = []
    for weight in (F(1),F(7,8),F(1,4),F(1,256)):
        for g in range(outcomes):
            costs = [cell_energy(x^g,2*qubits) for x in range(outcomes)]
            cold = [weight**v for v in costs]
            cols = (pure[g], pure[g^1])
            masses = [sum(a*b for a,b in zip(law,cold)) for law in cols]
            means = [sum(v*a*b for a,b,v in zip(law,cold,costs))/(norm*m)
                     for law,norm in zip(cols,masses)]
            hot = [(2*a+b)/3 for a,b in zip(*cols)]
            norm = sum(a*b for a,b in zip(hot,cold))
            before = sum(v*a*b for v,a,b in zip(costs,hot,cold))/(m*norm)
            after = (2*means[0]+means[1])/3
            assert before == (2*masses[0]*means[0]+masses[1]*means[1])/(2*masses[0]+masses[1])
            assert norm == (2*masses[0]+masses[1])/3
            changed += before!=after
            tests += len(costs)
            if g==0 and weight==F(1,256):
                true_mass = sum(cold)/outcomes
                first_shift = [float(-log(norm/true_mass)/(m*log(256))),float(before-after)]
    assert changed and first_shift
    return tests, changed, first_shift


def trims():
    delta = F(1,3)
    tested = zero = 0
    for qubits in (1,2):
        effects = square_effects(qubits)
        dim = 1<<qubits
        for g in range(len(effects)):
            v = program_vector(qubits,g)
            for plane in range(dim-1):
                for value in (F(0),F(1,1000),F(-1,97),F(1,99)):
                    sin = 2*value/(1+value**2)
                    cos = (1-value**2)/(1+value**2)
                    psi = list(v)
                    a,b = v[plane:plane+2]
                    psi[plane:plane+2] = [a*cos-b*sin,a*sin+b*cos]
                    assert sum((x-y)**2 for x,y in zip(psi,v)) <= (delta/(2*dim))**2
                    saved = []
                    for e in effects:
                        tau = sum(e[i][i] for i in range(dim))/dim
                        q = expectation(v,e)
                        p = expectation(psi,e)
                        minor = max(0,q-delta*tau)
                        assert abs(p-q)<=delta*tau and minor<=p
                        saved.append(minor)
                        tested += 1
                        zero += minor==0
                    assert sum(saved)>=1-delta
    return tested,zero


def finite_budgets():
    m = 10**18
    lower, upper = endpoint_envelope(m,512,100)
    # Integer log bounds: ln 2 < 7/10 and ln(4097) < 9.
    # sqrt(H+d bits+h) and sqrt(net) are bounded above by the next integers.
    assert 2*(100+10*F(7,10)) <= 15**2
    assert 2*512*9 <= 96**2
    assert 3840*(15+96)**2 < m*F(69,10**7)**2
    assert -0.00005 < lower <= 0 < upper < 0.000007
    block = endpoint_envelope(m,2,100,sectors=1<<20000)
    assert block[1]<.00005
    # Uniform sufficient budget at arbitrary size. Rational upper bounds for roots.
    assert F(196,10**7)**2 > F(3840,10**13)
    assert F(1415,1000)**2>2
    assert F(1,8*10**6)+F(196,10**7)*(1+F(1415,1000)) < F(5,10**5)
    return lower, upper, block[1]


if __name__=="__main__":
    for qubits in (1,2):
        print("Qubits, exact thermal atoms, changed normalized means, endpoint/mean shifts",
              qubits, thermal_controls(qubits), flush=True)
    print("Hot minorants and zero entries",trims(),flush=True)
    print("Certified finite dimension budgets",finite_budgets())
