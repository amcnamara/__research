"""Hidden bipartite twins and an extra row killing the first solution."""

from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    acquire,evaluate,filtered,possible,read,saturated,unknown)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import decide
from testing_public_signed_triples_without_a_complete_border import encode,polar
from testing_the_prescribed_classes_of_hidden_binary_products import binary_system


def base(k):
    pairs = [(-i,-j) for i in range(1,k+1) for j in range(k+1,2*k+1)]
    return binary_system(2*k,pairs,37)


def words(n,eqs):
    return [x for x in range(1<<n) if all(not evaluate(f,x) for f in eqs)]


def known():
    T = base(5)
    q = {3,12,48}
    assert decide(10,T)[1]==684 and evaluate(q,684)
    assert len(words(10,T+[q]))==44
    assert decide(10,T+[q])[0]=="outside"
    assert unknown(10,T+[q])[:2]==(4,25)
    for g in (q,T[-1]^{0}):
        H = T+[g]
        keep = [possible(10,saturated(10,H[:i]+H[i+1:]),f^{0})
                for i,f in enumerate(H)]
        print("10 bits, live calls, hits, extraction",sum(keep),len(words(10,H)),unknown(10,H))
        assert all(keep)==(q==g)
    # Comparison supplied to the separate mixed-exception acquisition.
    T = base(4)
    q = {3,12}
    y,log = filtered(8,T,q)
    assert y==81 and unknown(8,T+[q])[:2]==(81,16)
    rows = [q.copy()]+[f^q for f in T]
    for f in T:
        rows[0] ^= f
    assert set(words(8,rows))==set(words(8,T+[q]))
    assert unknown(8,rows)[0] is None
    print("8 bits, true, indexed hit, mixed failure",len(words(8,rows)),y,log)


def physical():
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field, Selector, antecedents, packet, probe, recover, short_print)
    tiny = packet()
    T = base(5)
    T[14] ^= T[0]
    g = {3,12,48}^T[0]
    for sign in (0,1):
        rows,mark = encode(10,T+[g],sign,10+sign,preserve=True)
        n,R,expand,_,_ = acquire(rows)
        assert decide(n,R)[0]=="outside" and min(map(polar,R))>=4
        word,slot,log = read(rows)
        assert word and word[mark]==sign and len(words(n,R))==44
        st,x,_ = decide(n,R[:slot]+R[slot+1:])
        assert st=="verified" and evaluate(R[slot],x)
        print("sign, rows, index, rejected, mark, log",sign,len(rows),slot,x,mark,log)
        assert recover(rows)[0]=="outside"
        antecedents(rows)
        probe(Field(1<<38),Selector(word,rows,sign))
        short_print(tiny,sign,word[mark])
        # Exclude a consequence of the base. Keep an independent augmented
        # row in the full equation basis, with no literal padding to reveal it.
        rows,_ = encode(10,T+[T[-1]^T[1]^{0}],sign,10+sign,preserve=True)
        n,R,_,_,_ = acquire(rows)
        assert not words(n,R) and read(rows)[0] is None
        print("sign, rows, no hit",sign,len(rows))


if __name__=="__main__":
    known()
    physical()
