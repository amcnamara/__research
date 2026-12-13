"""Mark the zero-shift side using only affine diagonal forms, no conflicts."""
from collections import Counter


def comparisons(p,t):
    """p counts every observed form. Bit zero is the constant one.
    Each answer certifies that the event t selects the equal-color comparison.
    """
    unmated = {a for a in p if a>=2 and not p[a^1]}
    endpoints = {a for a in p if a>=2 and p[a]==12 and p[a^1]==4}
    repeated = {u for u in unmated if p[u]>=2}
    left = {x:[u for u in repeated if u^x in repeated] for x in endpoints}
    parts = {r for r in unmated if r^t in unmated}
    for r in parts:
        for y in endpoints:
            s = r^y
            if s not in unmated or s^t^1 not in unmated:
                continue
            for x,halves in left.items():
                if x==y:
                    continue
                for u in halves:
                    if u==r or u^r in unmated:
                        yield x,y,u,r


def zero_polarity(p,t):
    proof = [next(comparisons(p,t^b),None) for b in (0,1)]
    ok, = [i for i,evidence in enumerate(proof) if evidence is not None]
    return t^ok


def fixed_shift(counts):
    return int(not any(a>=2 and counts[a]==13 and counts[a^1]==10 for a in counts))



def zero_side(p,available,t):
    endpoints,unmated,left = available
    for r in unmated:
        if r^t not in unmated:
            continue
        for y in endpoints:
            s = r^y
            if s not in unmated or s^t^1 not in unmated:
                continue
            for x,halves in left.items():
                if x!=y:
                    for u in halves:
                        if u==r or u^r in unmated:
                            return x,y,u,r
    return None


def token_rows(forms):
    """Class signatures in the entire space of constant XORs of leaves."""
    basis = {}
    signature = [0]*len(forms)
    for i,f in enumerate(forms):
        v = f>>1
        names = 1<<i
        while v:
            lead = v.bit_length()
            if lead not in basis:
                basis[lead] = v,names
                break
            p,g = basis[lead]
            v ^= p
            names ^= g
        else:
            while names:
                bit = names & -names
                signature[bit.bit_length()-1] |= 1<<i
                names ^= bit
    groups = {}
    for f,v in zip(forms,signature):
        assert v!=0
        groups.setdefault(v,[]).append(f)
    for g in groups.values():
        u = 0
        for f in g:
            u ^= f
        assert u==1
    return tuple(groups.values())


def received(forms,marker):
    """Only the counted affine columns and the chosen marker. Promise as in the note."""
    p = Counter(forms)
    first = {}
    for i,f in enumerate(forms):
        first.setdefault(f,i)
    assert marker>=2 and marker in p and marker^1 in p
    ids = [f for f,n in p.items() if f>=2 and n>=16 and p[f^1]>=16 and first[f]<first[f^1]]
    k = 0
    rows = ()
    if ids:
        k = (len(ids)-13)//2
        assert k>0 and k%15==0 and len(ids)==2*k+13
        assert all(p[f]==p[f^1]==k+1 for f in ids)
        leaves = [f for f,n in p.items() if f>=2 and (n,p[f^1]) in ((k+5,1),(k+8,4))]
        rows = token_rows(leaves)
        assert len(rows)==2*k
        for row in rows:
            assert len(row)==len(ids)
    else:
        ids = [f for f,n in p.items() if f>=2 and n==p[f^1]==1 and first[f]<first[f^1]]
        assert len(ids) in (13,14)
    kappa = fixed_shift(p)
    endpoints = {a for a in p if a>=2 and p[a]==12 and p[a^1]==4}
    unmated = {a for a in p if a>=2 and not p[a^1]}
    repeated = {a for a in unmated if p[a]>=2}
    left = {x:u for x in endpoints if (u:=[v for v in repeated if v^x in repeated])}
    def zero(f):
        out = [zero_side(p,(endpoints,unmated,left),f^s) for s in range(2)]
        side, = [i for i,r in enumerate(out) if r is not None]
        return f^side
    zeros = [zero(f) for f in ids]
    b0 = zero(marker)
    polarity = [int(v!=f) for f,v in zip(ids,zeros)]
    reverse = 1-polarity[0]
    signed = [(first[f],int(s==polarity[0])) for f,s in zip(ids,polarity)]
    recognized = []
    for row in rows:
        named = []
        for leaf in row:
            pair, = [(i,s) for i,f in enumerate(zeros) for s in (0,1) if leaf^s^f in p]
            named.append((*pair,first[leaf]))
        assert len({i for i,_,_ in named})==len(ids)
        assert len({s for _,s,_ in named})==1
        recognized.append(sorted(named))
    assert sum(row[0][1] for row in recognized)==k
    n = len(ids)
    answer = []
    for v in range(2):
        b = v^int(b0==marker)
        offset = n+kappa+b if reverse else -kappa-b
        residues = offset%3,offset%5
        kept = [z for z in range(k,n-k+1) if (z%3,z%5)==residues]
        answer.append((b,residues,kept))
    return kappa,signed,recognized,answer
