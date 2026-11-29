"""Recover a scored ordinary word by keeping a weighted commuting family of named Pauli axes."""

from collections import Counter, defaultdict
from itertools import combinations

from rounding_named_pauli_clause_measurements import multiply, ordinary_loss, symplectic


def commuting_cover(occurrences,width):
    residual=dict(occurrences)
    tight=set()
    packing=[]
    for p,q in combinations(sorted(occurrences),2):
        if p in tight or q in tight or not symplectic(p,q,width):
            continue
        delta=min(residual[p],residual[q])
        packing.append((p,q,delta))
        for v in (p,q):
            residual[v]-=delta
            if not residual[v]:
                tight.add(v)
    return tight,packing


def zero_corner_eighths(constraints):
    basis={}
    for mask,b in constraints:
        while mask:
            j=mask.bit_length()-1
            if j not in basis:
                basis[j]=mask,b
                break
            other,r=basis[j]
            mask^=other
            b^=r
        else:
            if b:
                return 0
    return 8>>len(basis)


def complete_affine_word(clauses,forms):
    rows=[[(forms[abs(v)][0],forms[abs(v)][1]^int(v<0)) for v in row] for row in clauses]
    counts=defaultdict(list)
    for i,row in enumerate(rows):
        bits=row[0][0]|row[1][0]|row[2][0]
        while bits:
            p=bits&-bits
            bits^=p
            counts[p].append(i)
    expectation=sum(zero_corner_eighths(row) for row in rows)
    seed=0
    for p,affected in sorted(counts.items()):
        children=[]
        for bit in (0,1):
            amount=0
            for i in affected:
                amount+=zero_corner_eighths((a&~p,b^(bit*bool(a&p))) for a,b in rows[i])
            children.append(amount)
        bit=int(children[1]<children[0])
        if bit:
            seed|=p
        for i in affected:
            rows[i]=[(a&~p,b^(bit*bool(a&p))) for a,b in rows[i]]
    word={v:((a&seed).bit_count()%2)^b for v,(a,b) in forms.items()}
    assert 8*ordinary_loss(clauses,word)<=expectation
    return word,expectation


def cover_word(clauses,width,operators):
    counts=Counter(operators[abs(v)][0] for row in clauses for v in row)
    removed,packing=commuting_cover(counts,width)
    basis={}
    for p in sorted(set(counts)-removed):
        target=p
        for j,(q,_) in sorted(basis.items(),reverse=True):
            if target>>j&1:
                target^=q
        if target:
            # Store a linear reduction basis. Establish signed reconstruction below on this basis.
            basis[target.bit_length()-1]=(target,1<<len(basis))
    ordered=sorted(basis.items(),reverse=True)
    masks={}
    free=len(basis)
    for p in counts:
        target=p
        phase=mask=acc=0
        for j,(q,b) in ordered:
            if target>>j&1:
                target^=q
                phase+=multiply(acc,q,width)
                acc^=q
                mask^=b
        if target:
            masks[p]=(1<<free,0)
            free+=1
        else:
            assert phase%2==0
            masks[p]=(mask,(phase//2)%2)
    forms={v:(masks[p][0],masks[p][1]^s) for v,(p,s) in operators.items()}
    word,initial=complete_affine_word(clauses,forms)
    cover_cost=sum(counts[p] for p in removed)
    assert cover_cost<=2*sum(w for _,_,w in packing)
    return word,initial,cover_cost,packing
