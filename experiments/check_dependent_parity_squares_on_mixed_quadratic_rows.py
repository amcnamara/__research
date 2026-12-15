"""A fully mixed small print and two complete sparse fixed-shear prints."""
from itertools import combinations
from math import comb
from struct import pack

from dependent_parity_squares_around_one_clause import lifted,sample,raw,verify_pins,read_paths
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_horn_deletions_that_change_under_identical_mixed_rows import masks
import safe_substitutions_before_guessing_hidden_parity_sites as safe
from hashlib import sha256


def dense():
    n,H,B = lifted(3,sample(1),0,share=False)
    seed = 281497
    N,rows,names = hidden(n,masks(n,H),seed)
    digest = sha256()
    for row in rows:
        digest.update(row.to_bytes((N*N+N+8)//8,"little"))
    print("dense",n,N,len(rows),seed,digest.hexdigest())
    # No names, seed, generating corners or deletion budget below.
    accepted = []
    for reading in raw.presentations(raw.recover(N,rows)):
        G = raw.corner_list(reading)
        if raw.links(n,G) is None:
            continue
        assert sum(verify_pins(n,G).values())==2*n
        ans,w,cases = read_paths(n,G)
        if ans=="OPEN":
            ans,w = safe.decide(n,G,4)
        assert ans=="YES"
        word = reading.lift(w)
        assert not raw.values(rows,raw.point(N,word))
        old = raw.values(names[3:3+n],2*word+1)
        assert all(old&m!=a for m,a in H)
        accepted.append((cases,old))
    assert accepted
    print("dense lifts",accepted)


def size(n):
    return 3+n+comb(n,2)+9*comb(n,3)


def wire(i):
    # Hidden bit i=1..N is physical i plus predecessor, translated every fifth.
    return ({i} | ({i-1} if i>1 else set()) | ({0} if i%5==0 else set()))


def monomial(N,i,j):
    # Index zero denotes the constant wire. Keep squarefree normal form.
    if i==j:
        return i
    return min(i,j)*(N+1)+max(i,j)


def layout(n):
    """Known row order in the larger control. One possible delta per clause."""
    N = size(n)
    a,b,r = map(wire,[1,2,3])
    x = [wire(i+4) for i in range(n)]
    def product(u,v):
        row = set()
        for i in u:
            for j in v:
                row ^= {monomial(N,i,j)}
        return row

    yield product(a,b) ^ {0}, None
    yield product(a,r), None
    symbols = {():a, **{(j,):v for j,v in enumerate(x)}}
    for length in [2,3]:
        for t in combinations(range(n),length):
            symbols[t] = wire(3+len(symbols))
            yield product(symbols[t[:-1]],x[t[-1]]) ^ symbols[t], None
    for t,v in symbols.items():
        if t:
            yield product(r,v),None
    pos = 2+len(symbols)
    for t in combinations(range(n),3):
        scope = sum(1<<i for i in t)
        for m in range(8):
            pos += 1
            v = sum(1<<i for j,i in enumerate(t) if m >> j & 1)
            delta = set()
            for k in range(8):
                if k&m == m:
                    delta ^= symbols[tuple(i for j,i in enumerate(t) if k >> j & 1)]
            assert delta
            yield product(r,wire(pos)), ((scope,v),delta)
    assert pos==N


def writer(n,H):
    # Adjacent XOR of complete consecutive rows is invertible.
    active = set(H)
    previous = set()
    for base,additional in layout(n):
        if additional is not None and additional[0] in active:
            active.remove(additional[0])
            base ^= additional[1]
        yield sorted(previous ^ base)
        previous = base
    assert not active


def complete(n,w):
    # The structural section. Choose all free slack bits zero.
    bits = [1,1,0]+[(w>>i)&1 for i in range(n)]
    for length in [2,3]:
        for t in combinations(range(n),length):
            bits.append(int(all((w>>i)&1 for i in t)))
    bits.extend([0]*(8*comb(n,3)))
    assert len(bits)==size(n)
    out = [1]
    for i,bit in enumerate(bits,1):
        out.append(bit ^ (out[-1] if i>1 else 0) ^ int(i%5==0))
    return bytes(out)


def value(N,x,row):
    ans = 0
    for token in row:
        i,j = divmod(token,N+1)
        ans ^= x[i] & x[j]
    return ans


def fixed_shear(N,rows):
    n = 3
    while size(n)<N:
        n += 1
    assert size(n)==N
    G = []
    row = set()
    for encoded,(base,additional) in zip(rows,layout(n),strict=True):
        assert encoded==sorted(set(encoded))
        row ^= set(encoded)
        if row!=base:
            assert additional is not None and row^base==additional[1]
            G.append(additional[0])
    ans,w,count = read_paths(n,G)
    if w is None:
        return ans,None,count
    x = complete(n,w)
    assert not any(value(N,x,t) for t in rows)
    return ans,x,count


def controls():
    for k in [7,8]:
        C = sample(k)
        if k==7:
            C.append(C[0])
        n,H,B = lifted(3,C)
        assert n==35 and len(H)==192
        N = size(n)
        rows = list(writer(n,H))
        digest = sha256()
        for t in rows:
            digest.update(pack("<I"+"Q"*len(t),len(t),*t))
        ans,x,count = fixed_shear(N,rows)
        assert ans==("YES" if k==7 else "NO") and count==8
        failed = []
        # Check the same explicit polynomial section even on every bad input.
        for old in range(8):
            word = 4*(old | ((7^old)<<3) | (old<<6))
            for j,c in enumerate(C):
                h,i,z = [(old>>v & 1)==sign for v,sign in c]
                word |= (int(not h and i) + 2*i) << (11+3*j)
            y = complete(n,word)
            bad = sum(value(N,y,t) for t in rows)
            assert (bad==0)==(old>=k)
            failed.append(bad)
        print("large",k,N,len(rows),sum(map(len,rows)),digest.hexdigest(),
              ans,sha256(x[1:]).hexdigest() if x else None,failed,flush=True)


if __name__=="__main__":
    controls()
    dense()
