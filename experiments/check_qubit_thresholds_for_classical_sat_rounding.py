"""Verify the line-to-clause price, finite sign tables, Clifford phases and cubic trace certificates."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from rounding_named_pauli_clause_measurements import (
    draw_word, lift_frame, lines, multiply, ordinary_loss, random_frame, sign_table, symplectic, y_count,
)


def forbidden_row(scope,w):
    return tuple(-v if (w>>i)&1 else v for i,v in enumerate(scope))


def line_rows(line_list):
    return [forbidden_row((a,b,c),w) for a,b,c,r in line_list for w in range(8) if w.bit_count()%2!=r]


def hidden_scores(clauses,word,seed):
    result=[]
    for decorated in (False,True):
        _,_,blocks=print_native(clauses,decorated)
        printed,mapping=transformed([r for b in blocks for r in b],Random(seed+decorated))
        source_word=lift_named_word(clauses,word,decorated)
        named={abs(z):source_word[v]^(z<0) for v,z in mapping.items()}
        score=literal_score(printed,named)
        assert score==ordinary_loss(clauses,word)
        result.append((len(printed),score))
    return result


def third_trace(k,word):
    d=1<<k
    re=np.zeros((d,d),dtype=np.int64)
    im=np.zeros((d,d),dtype=np.int64)
    for x,z in product(range(d),repeat=2):
        p=x*d+z
        if p==0:
            continue
        imag=y_count(p,k)
        s=((word>>p)&1)^(imag//2%2)
        matrix=im if imag%2 else re
        for i in range(d):
            matrix[x^i,i]+=1-2*(s^((z&i).bit_count()%2))
    assert np.array_equal(re,re.T) and np.array_equal(im,-im.T)
    return int(np.trace((re@re)@re)-3*np.trace((im@im)@re))


def complete_prices():
    prices=[]
    for k in range(2,6):
        flags=sign_table(k)
        line_list=list(lines(k))
        bad=sum(((flags>>a)^(flags>>b)^(flags>>c)^r)&1 for a,b,c,r in line_list)
        d=1<<k
        assert 6*(len(line_list)-2*bad)*d==third_trace(k,flags)
        assert 8*bad<3*len(line_list)
        prices.append((k,len(line_list),bad))
    assert [p[-1] for p in prices]==[3,63,1638,32087]
    l2=list(lines(2))
    full=[(sum(1<<(i-1) for i in (a,b,c)),s) for a,b,c,s in l2]
    losses=Counter(sum(((v&m).bit_count()%2)^s for m,s in full) for v in range(1<<15))
    real=[(m,s) for (m,s),(a,b,c,_) in zip(full,l2) if not any(y_count(v,2)%2 for v in (a,b,c))]
    assert min(losses)==3 and losses[3]==640 and len(real)==6
    assert min(sum(((v&m).bit_count()%2)^s for m,s in real) for v in range(1<<15))==1
    # Squared exact comparisons of beta <= 2 sqrt(d+1)/(d+2) to 1/4 and 1/2.
    assert 64*(64+1)<(64+2)**2 and 16*(16+1)<(16+2)**2
    return prices,losses[3]


def literal_cliffords():
    rng=Random(13491)
    tested=0
    for k in range(1,6):
        for _ in range(3):
            frame=random_frame(k,rng)
            g,s=zip(*(lift_frame(p,k,frame) for p in range(1<<(2*k))))
            assert len(set(g))==len(g)
            for a,b in (tuple(rng.sample(range(1<<(2*k)),2)) for _ in range(512)):
                assert symplectic(a,b,k)==symplectic(g[a],g[b],k)
                assert g[a^b]==g[a]^g[b]
                assert (multiply(a,b,k)+2*s[a^b]-2*s[a]-2*s[b]-multiply(g[a],g[b],k))%4==0
                tested+=1
    rows=line_rows(lines(2))
    ops={v:(v,0) for v in range(1,16)}
    words=[draw_word(ops,2,rng) for _ in range(40)]
    assert all(ordinary_loss(rows,w)==3 for w in words)
    return tested,hidden_scores(rows,words[0],8478)


if __name__=="__main__":
    print("Qubits, isotropic lines, certified failures and minimizing two-qubit tables",complete_prices())
    print("Signed Clifford laws, hidden native scores on the two-qubit complete source",literal_cliffords())
