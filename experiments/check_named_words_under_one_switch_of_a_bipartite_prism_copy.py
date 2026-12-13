"""Stream every bare or decorated one-repeat clause in a fixed mixed-copy control.

The producer's original logical words are supplied for this witness check.
One packed byte stores up to eight complete assignments at a numbered site.
The registered-strength cost multiplies only the variable stars.
"""
from hashlib import sha256
from sys import argv

import numpy as np

from a_three_way_copy_in_simple_bipartite_prism_exchanges import probe,split,selected,bitset
from gaussian_witnesses_on_signed_ordinary_triples import _private_truths
from packed_numbered_prism_three_cycle_inputs import triangle_rich_cubic,template


def controls(sign,enable):
    net = probe(enable)
    states = tuple(w for _,w in net.states())
    d, = (w for w in states if w[0]==2)
    t,l = net.emit(d)
    s = split(t,l,d,sign)
    p = s.program
    j = p.prism()
    assert j.ground_factor==3**6<<1944
    words = []
    for w in states:
        b = int(w[0]==1)
        word = s.lift(bitset(selected(l,w)))
        logical = p.ground(word,(len(words)%2)*(j.ground_factor-1) if b else 0)
        u,v = j.probe
        assert ((logical>>u)&1)^v==b
        assert b or word==p.default
        words.append((b,logical))
    assert sorted(x for x,_ in words)==([0,1,1] if enable else [0])
    return j,words


def spin_bits(word,n):
    return np.unpackbits(np.frombuffer(word.to_bytes((n+7)//8,'little'),dtype=np.uint8),
                         bitorder="little")[:n]


def source(job,decorated):
    g,_ = triangle_rich_cubic(job.prism)
    n = len(g)
    v = np.arange(n,dtype=np.int32)
    a = n+3*v
    repeated = np.empty((n,5,3),np.int32)
    for j,(i,k,b) in enumerate(((v,a,0),(v,a,0),(a+1,a,0),(a+1,a+2,1),(a+2,a,0))):
        repeated[:,j,0],repeated[:,j,1],repeated[:,j,2] = i,k,b
    factors = np.concatenate((np.array([(x,y,1) for x,y in g.edges()],np.int32),
                              repeated.reshape(-1,3)))
    variable = np.ones(len(factors),dtype=bool)
    variable[g.size():].reshape(-1,5)[:,2:] = False
    assert variable.sum()*2==7*n
    anchor = 120*n+len(factors)+1
    # Use the registered low-name centers. All exterior names, pivots
    # and the common anchor are switched once for the entire comparison.
    rng = np.random.default_rng(663190+int(decorated))
    perm = np.arange(anchor+1,dtype=np.int32)
    rng.shuffle(perm[n+1:])
    centers = 1+30*(a+1)
    perm[1:n+1],perm[centers] = perm[centers].copy(),perm[1:n+1].copy()
    perm[1:] *= 1-2*rng.integers(0,2,anchor,dtype=np.int8)
    labels = perm[1:120*n+1].reshape(-1,30)
    labels = np.take_along_axis(labels,np.argsort(np.abs(labels),axis=1),axis=1)
    offsets = np.bitwise_xor.reduce(labels<0,axis=1)
    frame = rng.integers(0,2,(3*n,30),dtype=np.uint8)
    frame[:,0] ^= offsets[n:]^np.bitwise_xor.reduce(frame,axis=1)
    return factors,variable,perm,labels,offsets,frame,rng


def measured(j,labels,offsets):
    u,v,z = np.asarray(j.checks,dtype=np.int32).T
    left,right = np.abs(labels[u]),np.abs(labels[v])
    rhs = np.zeros_like(left)
    rhs[:,0] = z^offsets[u]^offsets[v]
    triples = np.stack((left,right,rhs),axis=2).reshape(-1,3)
    k,value = j.probe
    lane = np.abs(labels[k])
    last = np.zeros((14,3),np.int32)
    last[:,:2] = lane[:28].reshape(14,2)
    last[0,2] = value^offsets[k]
    rows = np.concatenate((triples,last))
    assert len(np.unique(rows[:,:2]))==2*len(rows)
    assert not np.isin(lane[-2:],rows[:,:2]).any()
    return rows,tuple(map(int,lane[-2:]))


def named(j,w,kind,labels,offsets,rng):
    n = len(offsets)//4
    want = spin_bits(w,n)^offsets[:n]
    u,v,z = np.asarray(j.checks,dtype=np.int32).T
    z = z.astype(np.uint8)
    k,t = j.probe
    bit = int(want[k]^offsets[k]^t)
    if kind=="random":
        free = rng.integers(0,2,(n,30),dtype=np.uint8)
        free[:,0] ^= np.bitwise_xor.reduce(free,axis=1)^want
        free[v] = free[u]
        free[v,0] ^= z^offsets[u]^offsets[v]
        free[k,1::2] = free[k,::2]
        free[k,0] ^= int(t)^offsets[k]
        free[k,28] ^= bit
    else:
        # Align every unconstrained lane up to parity. Put the comparison
        # bundles in a fixed basis so both lists and both signs share one word.
        free = (labels[:n]>0).astype(np.uint8)
        free[:,0] ^= np.bitwise_xor.reduce(free,axis=1)^want
        if kind=="common":
            free[u] = 0
            free[u,0] = want[u]
        free[v] = free[u]
        free[v,0] ^= z^offsets[u]^offsets[v]
        free[k] = 0
        free[k,0] = int(t)^offsets[k]
        free[k,28] = bit
    assert np.array_equal(np.bitwise_xor.reduce(free,axis=1),want)
    return free


def base_words(decorated,*,build=controls,replacements=120):
    jobs = {(s,e):build(s,e) for s in (False,True) for e in (True,False)}
    org = jobs[False,True][0]
    factors,variable,perm,labels,offsets,frame,rng = source(org,decorated)
    n = len(labels)//4
    # Both probe bundles may differ. Reserve the same two bundles for
    # the common default, also when only one of them is measured.
    probes = set(j.probe for j,ws in jobs.values())
    assert len(probes)==2
    words = []
    memberships = []
    for sign in (False,True):
        for enable in (True,False):
            j,choices = jobs[sign,enable]
            checks,tap = measured(j,labels,offsets)
            if enable:
                first,earlier = checks,tap
            else:
                assert earlier==tap
                changed = len(set(map(tuple,first))-set(map(tuple,checks)))
                assert changed==replacements
                print("equal tap",tap,"change",changed,"of",len(checks),flush=True)
            for index,(bit,w) in enumerate(sorted(choices)):
                kinds = ("common",) if not bit else (("random","align") if index==1 else ("random",))
                for kind in kinds:
                    free = named(j,w,kind,labels,offsets,rng)
                    if not bit:
                        for k,t in probes:
                            assert ((w>>k)&1)==t
                            free[k]=0
                            free[k,0]=t^offsets[k]
                        if not words:
                            words.append(free)
                        else:
                            assert np.array_equal(words[0],free)
                        i = 0
                    else:
                        words.append(free)
                        i = len(words)-1
                    memberships.append((i,checks,tap,bit))
    assert len(words)==7
    mask = (1<<len(words))-1
    # Build all complete words together, with one bit per alternative.
    packed = np.zeros(len(perm),dtype=np.uint8)
    packed[np.abs(labels[n:])] = frame*mask
    packed[np.abs(perm[-1])] = int(perm[-1]<0)*mask
    for i,w in enumerate(words):
        packed[np.abs(labels[:n])] |= w<<i
    assert np.array_equal(packed[np.abs(labels[n:])],frame*mask)
    for i,checks,tap,b in memberships:
        u,v,z = checks.T
        assert np.array_equal((packed[u]^packed[v])>>i&1,z)
        assert (int(packed[tap[0]]^packed[tap[1]])>>i&1)==b
    print("N",n,"pins",frame.size,"base words",len(words),"memberships",len(memberships),flush=True)
    return factors,variable,perm,packed,mask


def score(decorated,*,build=controls,replacements=120):
    factors,variable,perm,packed,mask = base_words(decorated,build=build,replacements=replacements)
    n = (len(perm)-len(factors)-2)//120
    anchor = len(perm)-1
    form,stride = template(decorated)
    width = mask.bit_count()
    private = np.asarray(_private_truths(decorated),dtype=np.uint8)
    # Each row in the packed word contains one bit from each completion.
    total = anchor+30*len(factors)*stride
    assert total < 1<<31
    bits = np.empty(total+1,dtype=np.uint8)
    bits[:len(packed)] = packed
    counts = np.zeros((2,width),dtype=np.int64)
    histogram = np.zeros(mask+1,dtype=np.int64)
    raw = np.zeros(width,dtype=np.int64)
    digest = sha256()
    batch = 2048
    for start in range(0,len(factors),batch):
        end = min(start+batch,len(factors))
        a,b,t = factors[start:end].T
        block = np.empty((end-start,30,4+stride),dtype=np.int32)
        piv = perm[120*n+1+start:120*n+1+end]
        block[:,:,0] = piv[:,None]
        block[:,15:,0] *= -1
        for j,x in enumerate((a,b),1):
            block[:,:,j] = perm[x[:,None]*30+np.arange(1,31)]
        block[:,0,1] *= 2*t-1
        block[:,:,3] = perm[-1]
        block[:,:,4:] = anchor+1+np.arange(30*stride*start,30*stride*end,dtype=np.int32).reshape(-1,30,stride)
        # Solve both signed banks then instantiate the ordinary private truth table.
        x,y = block[:,:,1],block[:,:,2]
        def truth(ids):
            return bits[np.abs(ids)]^((ids<0).astype(np.uint8)*mask)
        miss = mask^(truth(x)|truth(y))
        bits[np.abs(piv)] = 0
        paths = np.zeros((end-start,30,stride),dtype=np.uint8)
        for k in range(width):
            f = miss>>k&1
            positive = f[:,:15].sum(axis=1)
            negative = f[:,15:].sum(axis=1)
            pivot = positive>negative
            broken = np.minimum(positive,negative)
            vary = variable[start:end]
            counts[0,k] += broken[~vary].sum(dtype=np.int64)
            counts[1,k] += broken[vary].sum(dtype=np.int64)
            bits[np.abs(piv)] |= ((piv<0)^pivot).astype(np.uint8)<<k
            indices = ((block[:,:,0]<0)^((piv<0)^pivot)[:,None]).astype(np.uint8)
            indices += (truth(x)>>k&1)*2+(truth(y)>>k&1)*4
            paths |= private[indices]<<k
        bits[anchor+1+30*stride*start:anchor+1+30*stride*end] = paths.ravel()
        ids = block.reshape(-1,4+stride)
        rows = (ids[:,np.abs(form)-1]*np.sign(form)).reshape(-1,3)
        digest.update(memoryview(rows))
        l,r,s = rows.T
        bad = mask^(truth(l)|truth(r)|truth(s))
        histogram += np.bincount(bad,minlength=mask+1)
    for code,w in enumerate(histogram):
        raw += w*((code>>np.arange(width))&1)
    assert histogram.sum()==len(factors)*(750 if decorated else 570)
    assert np.array_equal(raw,counts.sum(axis=0))
    repeat = 2*n+31
    full = counts[0]+repeat*counts[1]
    pivots = (3*n)+(7*n//2)*repeat
    assert np.all(full[[0,2,5]]*16<45*pivots)
    expected = [
        ("892be7af953c6dae3a1d8daf8bc27f6c6d34f77dbc709734243da146810fb9f1",
         "7dda59f4bacb4b48861142329de76c65641aba3b297fc85e2794875eacfb6380"),
        ("e9044112330c91ee1334f91467b54b84c9a5ffb5d0f8b58c98301aa81d00a4a6",
         "2256bfea9a9d047f9bae3e87a3835f97560115cdf71e58c978dff8cb4e1c1f9c"),
    ]
    hashes = (digest.hexdigest(),sha256(memoryview(bits)).hexdigest())
    if build is controls:
        assert n==73948 and hashes==expected[int(decorated)]
    print("decorated",decorated,"rows",histogram.sum(),"digest",digest.hexdigest())
    print("packed",total,sha256(memoryview(bits)).hexdigest())
    print("single",raw.tolist(),"at",45*len(factors),"/16")
    print("full",full.tolist(),"at",45*pivots,"/16")
    return hashes


if __name__=="__main__":
    score(bool(int(argv[1])))
