"""Send a table index first, get one old bit. Verify 32 genuine reprint pairs."""

from collections import Counter
from fractions import Fraction as F
from math import comb
from random import Random
from unittest.mock import patch

from the_exterior_keeps_a_short_table_but_hides_its_row import (
    incidence,key,old,late,owners,old_bit,parity,rank,
)


def read(n,rows):
    T = old.tables(rows)
    names = owners(T)
    order = sorted(names)
    pos = {v:i+1 for i,v in enumerate(order)}
    def remap(c):
        return tuple((1 if v>0 else -1)*pos[abs(v)] for v in c)
    clauses = [remap(c) for c in rows if all(abs(v) in names for v in c)]
    erased = {tuple(sorted(map(abs,c))) for c in rows if all(abs(v) in names for v in c)}
    assert len(clauses)==222
    for scope in erased:
        del T[scope]
    g, = key.guard(T)
    variables,B,_ = key.projection(T,dict.fromkeys(names))
    assert variables==order
    # Both endpoint arrays are checked on all unaltered clauses at all keys.
    first,second = key.representatives(n,T,g,order,B,rows,erased)
    del T
    loops = incidence(n,rows)
    values = [sum((((first[t]^second[t])>>j)&1)<<i for i,t in enumerate(loops))
              for j in range(32)]
    reps = [sum(((first[t]>>j)&1)<<i for i,t in enumerate(order)) for j in range(32)]
    assert all(key.key(v,B)==j for j,v in enumerate(reps))
    assert len(loops)==8 and len(set(values))==8 and all(v.bit_count()==4 for v in values)
    return values,clauses,B,reps


def groups(values,B):
    ann = [q for q in range(1,32)
           if all(not parity(q&(i^j)) for i,x in enumerate(values)
                  for j,y in enumerate(values) if x==y)]
    physical = {}
    for q in ann:
        w = 0
        for i in key.bits(q):
            w ^= B[i]
        physical[w] = q
    # Least independent rows in physical order. The whole set is intrinsic
    # to the early data, even if key basis and loop ordering are chosen later.
    rows = []
    for m in sorted(physical):
        if rank(rows+[m])>len(rows):
            rows.append(m)
    queries = [physical[m] for m in rows]
    assert len(queries)==3
    index = [sum(parity(q&j)<<i for i,q in enumerate(queries)) for j in range(32)]
    labels = {j:v for j,v in zip(index,values)}
    assert len(labels)==8 and all(labels[j]==v for j,v in zip(index,values))
    return queries,index,[labels[i] for i in range(8)]


def send(V):
    # Here affine functions on the six power coordinates form exactly
    # the even subspace on eight roots. Representatives vanish at zero.
    eligible = {}
    for mask in range(256):
        column = sum(parity(y&mask)<<j for j,y in enumerate(V))
        if parity(column)==0:
            word = column^(255 if column&1 else 0)
            if word:
                eligible.setdefault(word,(mask,column&1))
    assert rank(eligible)==6 and len(eligible)==63
    packets = []
    for word,(mask,c) in sorted(eligible.items()):
        if not word&7:
            msg = (word>>3)&15
            assert msg and word==((msg<<3)|(parity(msg)<<7))
            packets.append((msg,mask,c))
    assert len(packets)==15 and len({p[0] for p in packets})==15
    return packets


def answer(msg,clauses,B,queries):
    # Only on the special old inputs with odd parity in every clause.
    idx = sum(old_bit(clauses,B,q)<<i for i,q in enumerate(queries))
    encoded = (msg<<3)|(parity(msg)<<7)
    return encoded>>idx&1


def flip(clauses,x):
    return [tuple(-v if x>>(abs(v)-1)&1 else v for v in c) for c in clauses]


def verify(values,rows,B,reps):
    queries,index,V = groups(values,B)
    packets = send(V)
    original = old.restore(rows)
    trials = []
    for j,v in enumerate(reps):
        C = flip(rows,original^v)
        # Same polarity flip applies at every old occurrence, nowhere else.
        assert all(any(old.early.bit(v,l) for l in c) for c in C)
        assert old.restore(C)==v
        trials.append(C)
    print("true alteration keys",len(set(reps)),"questions",queries,
          "root order",V,"base",key.key(original,B),flush=True)
    outcomes = Counter()
    for msg,a,c in packets:
        table = [answer(msg,C,B,queries)^c for C in trials]
        assert table==[parity(a&v) for v in values]
        hits = sum(table)
        # Use the indicated mask iff it separates; otherwise fair.
        real = F(1,2)+F(hits,64)
        fake = F(hits,32)**2+F(32-hits,64)
        outcomes[(real,fake)] += 1
    print("sent 4 returned 1",outcomes,flush=True)
    assert outcomes==Counter({(F(5,8),F(7,16)):6,(F(3,4),F(1,2)):5,(F(7,8),F(11,16)):4})
    for g in range(5):
        # For each fixed root the lower g transmitted bits are replaced
        # by fair public signs. Enumerate all d signed answers, with any
        # one of them singled out. This computes the actual decision law
        # by symmetry even when some of the erased messages are zero.
        d = 1<<g
        h = F(sum(abs(2*i-d)*comb(d,i) for i in range(d+1)),d<<d)
        delta = [0]*d
        for bits in range(1<<d):
            vote = 1 if 2*bits.bit_count()<=d else -1
            for i in range(d):
                delta[i] += vote*(1-2*(bits>>i&1))
        assert all(F(v,1<<d)==h for v in delta)
        gaps = Counter()
        for msg,u,c in packets:
            p = F(sum(parity(v&u) for v in values),32)
            prob = [F(1,2)+h*(parity(v&u)-F(1,2)) for v in values]
            true = F(1,2)+sum(a*(parity(v&u)-F(1,2)) for a,v in zip(prob,values))/32
            test = F(1,2)+sum(prob)*(p-F(1,2))/32
            assert true==F(1,4)+p/2+h/4 and true-test==h*p*(1-p)
            gaps[true-test] += 1
        print("erased",g,"remaining signal",h,"gaps",gaps,flush=True)
    for d in [1,2,4,8]:
        random_feedback(d,V)


def random_feedback(d,V=None):
    assert 8%d==0
    n = 8//d
    # Enumerate the old index, the shared signs and the mask.
    hits = [0]*8
    fake = [0]*8
    for a in range(256):
        # E is the vector of test parities at the eight roots.
        E = a if V is None else sum(parity(a&v)<<j for j,v in enumerate(V))
        for R in range(256):
            code = 0
            for p in range(0,8,n):
                chunk = ((R^E)>>p)&((1<<n)-1)
                code |= (chunk.bit_count()>n//2)<<(p//n)
            for i in range(8):
                predict = (R>>i^code>>(i//n))&1
                hits[i] += 2*((E>>i)&1) if predict else 1
                fake[i] += 2*E.bit_count() if predict else 8
    h = F(sum(abs(2*i-n)*comb(n,i) for i in range(n+1)),n<<n)
    assert {F(v,2*256**2) for v in hits}=={F(1,2)+h/4}
    # Any two test parities are independent, even for the signed V.
    assert {F(v,16*256**2) for v in fake}=={F(1,2)+h/32}
    print("majority",d,"excess",h/4,h/32,flush=True)


def signed():
    C,x = old.plant(0)
    data = old.source(C,x,713)
    with patch.object(late,"PAD",old.PAD):
        f,_ = late.circuit(400,source=lambda:data)
    n,rows = f.full()
    del f
    _,signed_rows = late.rename(n,rows,Random(847))
    del rows
    print("signed",n,len(signed_rows),flush=True)
    verify(*read(n,signed_rows))


if __name__=="__main__":
    import sys
    for size in [1,2,4,8]:
        random_feedback(size)
    if "--signed" in sys.argv:
        signed()
