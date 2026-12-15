"""Small exact checks of stopped quantum access, with both public marker pins."""
from short_quantum_addresses_on_indexed_demand_trials import (
    Q, comb, product, cases, fixture, source, addresses, phases, walsh, matched,
    early, mixtures, counted_paths, expansion, public_rows, receive, slot,
)


def baseline():
    # These laws have the matching property on all linear and quadratic
    # expressions in the raw address bits, including repeated addresses.
    m=31
    l=fixture(m)
    assert (l.n,len(l.base),len(l.banks))==(292,1132,1488)
    c=(m+1)//2
    w=matched(m)
    assert w==Q(31,256)
    print("layout",l.n,8*comb(l.n,3),len(l.base),len(l.banks))
    raw = addresses(l,0),addresses(l,1)
    assert len(set(raw[0]) & set(raw[1]))==1
    old = public_rows(l,[source(l,0)]*2,(1,))
    changed={}
    for i,j in product((0,1),range(m)):
        r = [0,0]
        r[i]=1<<j
        trials = public_rows(l,[source(l,x) for x in r],(1,))
        support = {n for n,u,v in set(old[0])^set(trials[0])}
        assert raw[i][j+1] in support and len(support)==2
        assert {n for n,u,v in set(old[1])^set(trials[1])}==support
        changed[i,j]=support
    assert len(set().union(*changed.values()))==4*m
    # Reduced degree-two row moments, tested on both arms with all aliases.
    count=0
    for b in range(2):
        names={j:i for (v,i),a in changed.items() for j in a if v==b}
        for i,j in product(names,repeat=2):
            rank=len({names[i],names[j]})
            actual=sum((x>>names[i]) & (x>>names[j]) & 1 for x in cases(m))
            assert Q(actual,m+1)==w*Q(comb(c,rank),comb(m,rank))
            count+=1
    print("raw row pairs",count,"constant and first variable slots",raw[0][:2],raw[1][:2])
    # Single live half, one-or-all control. Every nonzero word of a
    # particular weight has the same projection onto the zero-frequency ray.
    for b in range(2):
        for x in cases(m):
            r=(x,0) if b==0 else (0,x)
            assert early(l,*r)[b]==w
            probs=mixtures(l,*r)
            assert probs[1-b]==Q(1,3)
            if x in (1,(1<<m)-1):
                trials=public_rows(l,[source(l,v) for v in r],(1,))
                word,=receive(l,(1,),trials).values()
                assert word[:2]==(1,b)
    for j in range(m+1):
        y=(1<<j)-1
        v,=set(early(l,y,y))
        assert v==Q(4*j*(m+1-j),(m+1)**2)
        if j:
            assert v>=w
            assert max(mixtures(l,0,y)[0],mixtures(l,y,0)[1])<=Q(1,3)
    D,L,R,F = [mixtures(l,*p) for p in ((0,0),(1,0),(0,1),(1,1))]
    assert L==R[::-1] and D[0]==D[1] and F[0]==F[1]
    assert sum(D)==Q(512,675) and sum(F)==Q(605,768)
    assert sum(L)==Q(267197,345600)
    print("sharp dead",sum(D),"other measured early exits",sum(L),sum(R),sum(F))
    # If the reference is replaced by a duplicate selected input and all
    # bits are one, the entire sign vector is global and detection vanishes.
    assert walsh((-1,)*32)[0]==-32
    # The same one-or-all example leaks via one parity. This is why the
    # directional argument uses genuine random multiparty bottom blocks.
    assert all(x.bit_count()%2 for x in cases(m))
    # One many-address Bernstein--Vazirani call on eight real positions.
    for x in range(256):
        trial=public_rows(l,(source(l,x),source(l,0)),(1,))
        data=phases(l,0,trial[0])[1:9]
        encoded=[prod_sign(data,S) for S in range(256)]
        out=walsh(encoded)
        assert out[x]==256 and sum(map(abs,out))==256
    print("eight-bit parity addresses",256)


def prod_sign(data,S):
    out=1
    for j,v in enumerate(data):
        if S>>j&1:
            out*=v
    return out


def beam_check():
    l=fixture(2)
    rows=counted_paths()
    assert len(rows)==15 and sum(Q(1,2**cost) for _,_,cost,_ in rows)==1
    assert {len(pairs) for *_,pairs in rows}!={1}
    for _,_,_,pairs in rows:
        for q in pairs:
            for m in range(64):
                if (q>>m)&1:
                    assert ((m&7)|(m>>3))!=7
    events=[expansion(l,x,y,rows) for x,y in product(range(8),repeat=2)]
    assert len(set(events))==30
    assert sum(v==0 for a in events for v in a)==594
    norms=[]
    for budget in range(2,6):
        mass=sum(sum(map(abs,pairs.values())) for _,_,cost,pairs in rows if cost<=budget)
        assert mass<=2**budget
        norms.append(mass)
    assert norms==[1,3,7,12]
    print("coherent lists",l.n,len(rows),len(events),len(set(events)),norms)


if __name__=="__main__":
    baseline()
    beam_check()
