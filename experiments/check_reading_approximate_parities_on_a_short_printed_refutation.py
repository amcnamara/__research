"""Check contextual clause records, sequential disturbance and degree-weighted site sampling."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import cos, sin, sqrt
from random import Random

import numpy as np

from short_parity_proofs_on_pauli_labelled_stars import masked_equation


def observable(operators, device):
    return [np.kron(np.kron(p if device==0 else np.eye(2),p if device==1 else np.eye(2)),
                    p if device==2 else np.eye(2)) for p in operators]


def bit(word, j):
    return word >> j & 1


def fails(row, mask, outcome):
    return sum(bit(outcome,j) ^ (literal<0) for j,literal in enumerate(row) if mask >> j & 1)%2 == 0


def incidence(rows):
    positions = defaultdict(list)
    for r,row in enumerate(rows):
        for j,literal in enumerate(row):
            positions[abs(literal)].append((r,j))
    return positions


def state_and_reports(seed, rows):
    rng = Random(seed)
    # GHZ, a Bell pair with a third pure state, or an eight-amplitude state.
    vector = np.zeros(8,complex)
    if seed%3 == 0:
        vector[[0,7]] = [1,1j]
    elif seed%3 == 1:
        vector[[0,6]] = [1,1]
    else:
        vector = np.array([complex(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(8)])
    vector /= np.linalg.norm(vector)
    rho = np.outer(vector,vector.conj())
    matrices, records = {},{}
    for device,r in product(range(3),range(len(rows))):
        angle = (r % 2)*0.4 + (0.02 if seed%2 else 0.6)*rng.uniform(-1,1)
        phi = rng.uniform(-1,1)
        direction = np.array([cos(angle),sin(angle)*np.exp(1j*phi)])
        p = np.outer(direction,direction.conj())
        matrices[device,r] = observable([p,np.eye(2)-p],device)
        first = rng.randrange(8)
        records[device,r] = (first,first^rng.randrange(1,8))
    return rho,matrices,records


def probability(state,effect):
    return max(0.0,float(np.trace(state@effect).real))


def scan_test(seed):
    rows=[(1,-2,4),(2,-3,5),(3,1,6),(1,7,8),(-1,9,10),(1,11,-12),(2,7,13)]
    masks=[3,3,3,7,5,7,4]
    # The first three row equations sum to 0=1.
    parity=[masked_equation(rows[r],masks[r]) for r in range(3)]
    assert set.symmetric_difference(set.symmetric_difference(parity[0][0],parity[1][0]),parity[2][0])==set()
    assert sum(rhs for _,rhs in parity)%2==1
    names=incidence(rows)
    rho,measure,words=state_and_reports(seed,rows)
    def pair_bad(i,r,j,s,wrong):
        return sum((p@q for a,p in enumerate(measure[i,r]) for b,q in enumerate(measure[j,s])
                    if wrong(words[i,r][a],words[j,s][b])),start=np.zeros_like(rho))
    row_bad={}
    agreement={}
    comparisons={}
    local={}
    for c,r in product(range(3),range(len(rows))):
        effect = sum((p for p,w in zip(measure[c,r],words[c,r]) if fails(rows[r],masks[r],w)),
                     start=np.zeros_like(rho))
        row_bad[c,r]=effect
        local[c,r]=probability(rho,effect)
        for a in set(range(3))-{c}:
            agreement[c,a,r] = probability(rho,pair_bad(c,r,a,r,lambda x,y:x!=y))
            for j,literal in enumerate(rows[r]):
                neighbors = names[abs(literal)]
                effect = sum((pair_bad(c,r,a,s,lambda x,y,j=j,k=k:bit(x,j)!=bit(y,k))
                              for s,k in neighbors),start=np.zeros_like(rho))/len(neighbors)
                comparisons[c,a,r,j] = effect
    delta=sum(probability(rho,m) for m in comparisons.values())/len(comparisons)
    eta=sum(local.values())/len(local)
    assert sum(agreement.values())/len(agreement) <= 4.5*delta+1e-12
    # A fixed contradiction of length three has incidence packing cost equal to the row count.
    assert 1/sqrt(len(rows)) <= sqrt(eta+3*delta)+6*sqrt(2*delta)+1e-12
    histories=prefix_tests=0
    for c,a,b in permutations(range(3)):
        for order in permutations(range(3)):
            states=[(rho,{})]
            previous=0.0
            for r in order:
                reduced=sum((state for state,_ in states),start=np.zeros_like(rho))
                effects=[row_bad[c,r],*(comparisons[c,a,r,j] for j in (0,1))]
                for effect in effects:
                    before,after = probability(rho,effect),probability(reduced,effect)
                    assert after <= (sqrt(before)+2*sqrt(previous))**2+1e-11
                    prefix_tests+=1
                states=[(p@state@p,{**stored,r:w}) for state,stored in states
                        for p,w in zip(measure[c,r],words[c,r])]
                previous+=agreement[c,b,r]
            total=stored_error=0.
            for state,stored in states:
                weight=np.trace(state).real
                row_errors=sum(fails(rows[r],masks[r],stored[r]) for r in order)
                disagreements=sum(bit(stored[r],1)!=bit(stored[(r+1)%3],0) for r in range(3))
                assert row_errors+disagreements>=1
                stored_error+=weight*(row_errors+disagreements)
                total+=weight
                histories+=1
            assert abs(total-1)<1e-12 and stored_error>=1-1e-12
    return histories,prefix_tests


def centered_vectors():
    # At three incident rows the unique dissenting device cycles. All three means are 1/3.
    signs=[[int(device!=row) for row in range(3)] for device in range(3)]
    same=sum(signs[i][r]!=signs[j][r] for i,j in permutations(range(3),2) for r in range(3))
    fresh=sum(signs[i][r]!=signs[j][s] for i,j in permutations(range(3),2)
              for r,s in product(range(3),repeat=2))
    assert F(same,18)==F(2,3) and F(fresh,54)==F(4,9)
    return F(same,18),F(fresh,54)


def repeated_records():
    # Simulate two-copy contextual reports in two ways. Each extra site is shared;
    # incident contexts are private and independent conditional on this site.
    rows=[(1,2,3),(1,4,5),(1,2,6)]
    positions=incidence(rows)
    kernels=defaultdict(F)
    for x,incident in positions.items():
        weight=F(1,len(rows)*3*len(incident))
        for (r,j),(s,k) in product(incident,repeat=2):
            kernels[(x,r,j,s,k)]+=weight
    assert sum(kernels.values())==1
    rng=Random(926)
    checks=0
    for trial in range(16):
        tables={(i,r,t):rng.randrange(64) for i,r,t in product(range(2),range(3),range(3))}
        projected=copied=full=F(0)
        for (_,r,j,s,k),w in kernels.items():
            for (_,t,l,u,v),p in kernels.items():
                a,b=tables[0,r,t],tables[1,s,u]
                first=bit(a,j)!=bit(b,k)
                second=bit(a,3+l)!=bit(b,3+v)
                projected+=w*p*first
                full+=w*p*(first or second)
        for site,incident in positions.items():
            for (t,_),(u,_) in product(incident,repeat=2):
                p=F(1,3*len(rows)*len(incident))
                copied+=p*sum(w*(bit(tables[0,r,t],j)!=bit(tables[1,s,u],k))
                              for (_,r,j,s,k),w in kernels.items())
        assert copied==projected<=full
        checks+=1
    # The XOR of an odd list of mask-valid atoms has the same required parity.
    masks=0
    for mask,rhs in product(range(1,8),(0,1)):
        atoms=[w for w in range(8) if ((w&mask).bit_count()%2)==rhs]
        for a,b,c in product(atoms,repeat=3):
            assert (((a^b^c)&mask).bit_count()%2)==rhs
            masks+=1
    return checks,masks


def bell_readout():
    from functools import lru_cache
    from check_pivots_from_received_row_parities import faces
    from check_short_parity_proofs_on_pauli_labelled_stars import folded_conflict
    from public_pauli_labels_on_folded_sat_stars import IndexedPauliLift,native_pauli_extension
    from short_parity_proofs_on_pauli_labelled_stars import PrintedConflict,ordinary_row

    rng=Random(119)
    old,conflict=folded_conflict(faces(),1,1,rng)
    lift=IndexedPauliLift(old,2)
    chosen=PrintedConflict(lift,conflict,rng).build()
    clauses=[ordinary_row(lift,key) for key in dict.fromkeys(chosen)]
    operators={abs(v):lift.named_site(abs(v))[1] for row in clauses for v in row}
    identity=np.eye(4)
    local=(np.eye(2),np.diag([1,-1]),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]))
    @lru_cache(maxsize=None)
    def matrix(axis,sign):
        p=np.array([[(-1)**sign]])
        for j in range(2):
            index=2*((axis>>(2+j))&1)+((axis>>j)&1)
            p=np.kron(p,local[index])
        return p
    local_checks=bell_checks=0
    for decorated in (False,True):
        rows,table,masks=native_pauli_extension(clauses,operators,2,decorated)
        for row,mask in zip(rows,masks):
            row_ops=[(-1)**(v<0)*matrix(*table[abs(v)]) for v in row]
            assert all(np.array_equal(p@q,q@p) for p,q in product(row_ops,repeat=2))
            result=identity
            for j,p in enumerate(row_ops):
                if mask>>j&1:
                    result=result@p
            assert np.array_equal(result,-identity)
            local_checks+=1
        bell=identity.ravel()
        for label in set(table.values()):
            p=matrix(*label)
            assert np.array_equal(np.kron(p,identity)@bell,np.kron(identity,p.T)@bell)
            bell_checks+=1
    return len(clauses),local_checks,bell_checks


if __name__=="__main__":
    tested=[scan_test(seed) for seed in range(12)]
    print("Sequential Born histories and prefix reference/validity bounds",
          tuple(map(sum,zip(*tested))))
    print("Attained same-context and independent-context site errors",centered_vectors())
    print("Repeated local projections and odd-list parity records",repeated_records())
    print("Refutation rows, native local Pauli products and Bell identities",bell_readout())
