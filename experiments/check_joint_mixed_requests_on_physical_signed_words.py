"""Evaluate joint positive and negative requests on the actual signed files."""
from itertools import permutations,combinations,product
from functools import reduce
from operator import xor
from random import Random

from serving_all_requested_parities_after_one_public_slot_bit import (
    Trial,labels,evaluate,colors,palette)
from mixing_the_slot_primaries_through_a_frozen_hub import fixture
from reading_the_signed_slot_lifts_at_the_first_missing_radius import complete
from spanning_the_signed_slot_words_by_moving_five_spares import (
    input_groups,lifted)


def live(trial):
    """All permutations are small-file references only."""
    W = [trial.primary(i,p) for i in range(len(trial.choices))
         for p in permutations(range(trial.n))]
    return len(W),lifted(trial.rows,trial.keys,W)


def counts(total,cols,Q):
    masks = [reduce(xor,(cols[a] for a in sub),0) for sub in Q]
    hit = []
    for y in range(1<<len(Q)):
        m = (1<<total)-1
        for i,v in enumerate(masks):
            m &= v if y>>i&1 else ~v
        hit.append(m.bit_count())
    return hit


def compile_edges(C,P,L):
    # A term 0 represents the constant one. P contains the actual
    # signed primary names and L maps their truth values to old slots.
    keys,products = (set(J) for J in input_groups(C))
    assert keys==set(map(abs,P))
    wires = {}
    for c in C:
        p = [x for x in c if abs(x) in keys]
        if len(p)!=2:
            continue
        out, = [x for x in c if x not in p]
        if abs(out) not in products:
            continue
        a,b = p
        # W_out + [out<0] = (W_a + [a>0])(W_b + [b>0]).
        f = {abs(out)}
        if a>0:
            f.add(abs(b))
        if b>0:
            f.add(abs(a))
        if (out<0)^((a>0) and (b>0)):
            f.add(0)
        w = tuple(sorted((abs(a),abs(b))))
        if w in wires:
            # A final XOR check could have this support too. Only the
            # singleton defining scope is needed on these prints.
            raise ValueError('ambiguous gate')
        wires[w] = f
    assert len(wires)==len(keys)*(len(keys)-1)//2
    def form(a):
        if a&1:
            yield 0
        for i,v in enumerate(P):
            if a&(2<<i):
                yield abs(v)
                if v<0:
                    yield 0
    X = [reduce(set.__xor__,({a} for a in form(v)),set()) for v in L]
    def pair(i,j):
        q = set()
        for a,b in product(X[i],X[j]):
            q ^= {max(a,b)} if a==b or min(a,b)==0 else wires[tuple(sorted((a,b)))]
        return q
    return X,pair


def frozen_chart(sign):
    C,P,L = complete(5,1,sign)
    T = Trial(C)
    total,cols = live(T)
    assert (len(C),len(T.keys),len(T.gates),total)==(84684,91,4095,2880)
    X,pair = compile_edges(C,P,L)
    def pos(i,a):
        return (6+i)*9+a
    def test(i,j,R):
        return reduce(set.__xor__,(pair(pos(i,a),pos(j,b)) for a,b in R),set())
    edge = test(0,1,[(0,1)])
    requests = [
        ('common path',[edge,test(1,2,[(1,2)])],48),
        ('different middle',[edge,test(1,2,[(3,2)])],0),
        ('independent pairs',[edge,test(2,3,[(2,3)])],24),
        ('two primaries',[X[pos(0,0)],X[pos(1,1)]],144)]
    for name,req,answer in requests:
        Q = [u-{0} for u in req]
        target = sum(int(0 not in u)<<i for i,u in enumerate(req))
        hist = counts(total,cols,Q)
        assert hist[target]==answer and all(hist[target^(1<<i)] for i in range(2))
        split,_ = T.joint(Q,target)
        status,w = T.radius(Q,target)
        assert split==(status if name=='two primaries' else 'outside')
        assert status==('verified' if answer else 'empty')
        assert all(T.radius([q],(target>>i)&1)[0]=='verified'
                   for i,q in enumerate(Q))
        print('all pairs',sign,name,list(map(len,Q)),target,hist,split,status,flush=True)
    for i in range(len(T.choices)):
        stats = {}
        assert T.split(i,[],stats) is None
        assert stats['ranks']==(17,78)


def compact(sign):
    _,_,_,C,_,P,L = fixture(s=6,pin=1,sign=sign,kind='suffix')
    T = Trial(C)
    total,cols = live(T)
    assert (len(C),len(cols),total,len(T.choices))==(14595,3699,17280,24)
    for i in range(24):
        stats = {}
        x,_ = T.split(i,[],stats)
        assert stats==dict(ranks=(26,50),candidates=31)
        assert x==10
    # The inverse is used only by this producer of tests.
    def request(slot,col):
        f = L[10*slot+col]
        args = [p for i,p in enumerate(P) if f&(2<<i)]
        return set(map(abs,args)), (1^f^sum(p<0 for p in args))&1
    Q0,t0 = request(6,0)
    for r,count in [(6,0),(7,576)]:
        Q1,t1 = request(r,1)
        goal = t0+2*t1
        q = [Q0,Q1]
        hist = counts(total,cols,q)
        assert hist[goal]==count
        assert all(T.joint([U],b,all_gates=True)[0]=='verified'
                   for U,b in zip(q,[t0,t1]))
        hit,w = T.joint(q,goal,all_gates=True)
        assert hit==('verified' if count else 'empty')
        print('compact',sign,r,goal,hist,hit,flush=True)
    random = Random(37)
    # Draw each support with guaranteed primary, product and prefix sites.
    prefixes = sorted(set(cols)-set(T.keys)-set(T.gates))
    q = [set(random.sample(T.keys,3)+random.sample(T.gates,5)+
             random.sample(prefixes,m-8)) for m in (53,68,75)]
    assert all(set(T.gates)&U and set(T.keys)&U and U-set(T.gates)-set(T.keys)
               for U in q)
    hist = counts(total,cols,q)
    for g,c in enumerate(hist):
        assert T.joint(q,g,all_gates=True)[0]==('verified' if c else 'empty')
    print('full bits',sign,len(C),len(cols),x,stats,hist,flush=True)


def placement():
    # Every two-bit labeling of the four nonpivot entries at order 3.
    cnt = 0
    for a,b in product(range(16),repeat=2):
        rows = [((r&3)<<1)^((r&12)<<2) for r in (a,b)]
        hits = {evaluate(3,rows,p) for p in permutations(range(3))}
        for t in range(4):
            assert (labels(3,rows,t) is not None)==(t in hits)
            cnt += 1
    R = Random(123)
    for n,k,_ in product(range(1,8),range(1,4),range(6)):
        rows = [R.getrandbits(1+n*n) for _ in range(k)]
        hits = {evaluate(n,rows,p) for p in permutations(range(n))}
        for t in range(1<<k):
            assert (labels(n,rows,t) is not None)==(t in hits)
            cnt += 1
    H = list(colors(20,3))
    assert all(any(len({h[i] for i in S})==3 for h in H)
               for S in combinations(range(20),3))
    assert labels(20,[2<<19],1) is not None
    assert labels(20,[1],0) is None
    remaining = [list(range(37,42)),list(range(5))]+[
        R.sample(range(42),5) for _ in range(128)]
    for h in palette(42,5):
        assert min(h)>=0 and max(h)<40
        remaining = [S for S in remaining if len({h[i] for i in S})<5]
        if not remaining:
            break
    assert not remaining
    print(cnt,'signatures,',len(H),'hashes, 130 recursive sets verified',flush=True)


if __name__=='__main__':
    placement()
    for sign in (0,1):
        compact(sign)
        frozen_chart(sign)
