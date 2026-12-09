"""Audit a reused parity table at actual addresses and Fourier sampling by direct amplitudes."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() & 1


def gate_walk(m, k, table):
    """Run the routing, each separate visit and the individual two-coin outcomes."""
    leaf_count = 1 << m
    node = 0
    for _ in range(m):
        node = 2*node + 1 + table(node)
    leaf = node - (leaf_count-1)
    shared = leaf_count-1 + k*leaf
    terminals = leaf_count-1 + k*leaf_count + 4*leaf
    accepted = 0
    for early, late in product(range(4), repeat=2):
        first = sum(table(shared+j) for j in range(k)) % 2
        if first == 0 and early == 0:
            output = terminals
        else:
            second = sum(table(shared+j) for j in range(k)) % 2
            output = terminals+1 if second and late==0 else terminals+2+second
        accepted += table(output)
    return accepted


def direct_reader(m, k, lookup):
    """Write only the selected addresses in a complete binary-tree and leaf layout."""
    prefix = 0
    for depth in range(m):
        prefix = (prefix<<1) | lookup((1<<depth)-1+prefix)
    leaf_start = (1<<m)-1
    sign = 0
    for column in range(k):
        sign ^= lookup(leaf_start+k*prefix+column)
    return lookup(leaf_start+(k<<m)+4*prefix+2+sign)


def parity_restriction(m, k, hidden, address):
    """Each named response reveals at most one of the m+k+1 unknown bits."""
    leaves = 1 << m
    index = address-(leaves-1)
    if index < 0:
        depth = (address+1).bit_length()-1
        return (hidden>>depth)&1
    if index < leaves*k:
        return (hidden>>(m+index%k))&1
    suffix = index - leaves*k
    if suffix >= 4*leaves:
        return 0
    leaf, terminal = divmod(suffix,4)
    if terminal<2:
        return 0
    return parity(leaf) ^ (terminal-2) ^ ((hidden>>(m+k))&1)


def shared_walk_cases():
    local = restricted = 0
    m,k = 2,2
    for routing in range(8):
        prefix = (routing&1)
        leaf = (prefix<<1) | ((routing>>(1+prefix))&1)
        for signs in range(256):
            for terminal in range(16):
                # All off-leaf terminal bits are one. The chosen nibble varies independently.
                other = 65535 ^ (15<<(4*leaf))
                word = routing | (signs<<3) | ((other | (terminal<<(4*leaf)))<<11)
                table = lambda i: (word>>i)&1
                actual = gate_walk(m,k,table)
                named = []
                def read(i):
                    named.append(i)
                    return table(i)
                decision = direct_reader(m,k,read)
                assert actual in ((12,16) if decision else (0,4))
                assert len(set(named))==len(named)==m+k+1
                local += 1
    for m,k in ((1,1),(3,1),(3,3),(5,4)):
        for hidden in range(1<<(m+k+1)):
            table = lambda i: parity_restriction(m,k,hidden,i)
            assert direct_reader(m,k,table)==parity(hidden)
            assert (gate_walk(m,k,table)>=12)==parity(hidden)
            restricted += 1
    m,k=257,251
    hidden=Random(83029).getrandbits(m+k+1)
    calls=[]
    def deep_read(i):
        calls.append(i)
        return parity_restriction(m,k,hidden,i)
    assert direct_reader(m,k,deep_read)==parity(hidden)
    assert len(set(calls))==m+k+1 and max(calls).bit_length()<=m+(k+5).bit_length()
    return local,restricted,len(calls),max(calls).bit_length()


def two_batch_capacity():
    """Exact minimax over both batches, freely changing the second list with the replies."""
    tables=range(128)
    answer=[]
    for t in tables:
        p=t&1
        leaf=2*p+((t>>(1+p))&1)
        answer.append((t>>(3+leaf))&1)
    masks=range(128)
    @cache
    def resolves(section,remaining):
        # Each whole-table pair with opposite labels must disagree on the final batch.
        a=[x for x in section if not answer[x]]
        b=[x for x in section if answer[x]]
        differences={x^y for x in a for y in b}
        return min((s.bit_count() for s in masks if not s&~remaining and all(s&d for d in differences)),default=8)
    costs=[]
    for first_size in range(4):
        best=8
        for chosen in combinations(range(7),first_size):
            batch=sum(1<<i for i in chosen)
            sections={}
            for t in tables:
                sections.setdefault(t&batch,[]).append(t)
            worst=max(resolves(tuple(part),127^batch) for part in sections.values())
            best=min(best,worst)
        costs.append(best)
    assert costs==[7,3,3,1]
    return costs


def direct_spectrum(signs):
    size=len(signs)
    result=[sum(value*(-1 if parity(i&j) else 1) for i,value in enumerate(signs))
            for j in range(size)]
    assert sum(a*a for a in result)==size*size
    return result


def reread_mass(bits,targets=None):
    size=len(bits)
    spec=direct_spectrum([1-2*bit for bit in bits])
    if targets is None:
        targets=range(size)
    return sum(weight**2*bits[target] for weight,target in zip(spec,targets,strict=True)),size**2


def fourier_controls():
    censuses=[]
    for m in (1,2,3):
        size=1<<m
        values=Counter()
        for table in range(1<<size):
            bits=[(table>>i)&1 for i in range(size)]
            num,den=reread_mass(bits)
            values[(den<3*num<2*den, 2*num==den)]+=1
        censuses.append((sum(v for (bad,_),v in values.items() if bad),values[True,True]))
    assert censuses==[(0,0),(0,0),(38,36)]
    for m in (3,4,6,9):
        bits=[int(i%8 in (4,7)) for i in range(1<<m)]
        spec=direct_spectrum([1-2*s for s in bits])
        assert {i:a for i,a in enumerate(spec) if a}=={0:1<<(m-1),3:-(1<<(m-1)),4:1<<(m-1),7:1<<(m-1)}
        assert sum(a*a for i,a in enumerate(spec) if bits[i])==1<<(2*m-1)
    return censuses


def quadratic(x,pairs):
    return sum((x>>(2*j))&1 and (x>>(2*j+1))&1 for j in range(pairs)) % 2


def modulated_rereads():
    """A fixed reread map can have collisions. Use its actual output distribution."""
    rng=Random(454237)
    trials=0
    for m in range(3,8):
        size=1<<m
        last=1<<(m-1)
        linear=range(last,size) if m%2 else range(size)
        support=tuple(range(last,size)) if m%2 else tuple(range(size))
        for kind in range(4):
            targets=list(range(size))
            rng.shuffle(targets)
            if kind==1:
                targets=[i//2 for i in targets]
            if kind==2:
                targets=[0 if i<size//2 else i for i in targets]
            if kind==3:
                targets=[0]*size
            counts=Counter(targets[y] for y in support)
            if m%2:
                square_sum=sum((counts[i]-counts[i|last])**2 for i in range(last))
            else:
                square_sum=sum(a*a for a in counts.values())
            observed=[]
            for ell in linear:
                bits=[quadratic(z,m//2)^parity(ell&z) for z in range(size)]
                amp=direct_spectrum([1-2*s for s in bits])
                assert {y for y,a in enumerate(amp) if a}==set(support)
                assert len({abs(amp[y]) for y in support})==1
                num=sum(a*a*bits[targets[y]] for y,a in enumerate(amp))
                assert num*len(support)==size*size*sum(w*bits[i] for i,w in counts.items())
                observed.append(len(support)-2*sum(bits[targets[y]] for y in support))
            assert sum(c*c for c in observed)==len(observed)*square_sum
            if 9*square_sum<len(support)**2:
                assert any(3*abs(c)<len(support) for c in observed)
            if kind==0 and m>=4:
                assert any(3*abs(c)<len(support) for c in observed)
            trials+=len(observed)
    return trials


if __name__=='__main__':
    print('Legal two-visit checks, parity restrictions, long adaptive reads and address bits',shared_walk_cases())
    print('Optimal second-batch capacities on the two-level path',two_batch_capacity())
    print('Middle and exactly half Fourier rereads in dimensions one through three',fourier_controls())
    print('Quadratic completions with independently mixed or collapsed targets',modulated_rereads())
