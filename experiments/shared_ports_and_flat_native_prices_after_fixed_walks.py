"""A connected two-port swap ring on which the full kernel preserves bad fibers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from writing_a_public_sat_word_after_a_local_walk_rejection import (
    SignedFourChecks, _physical_word, literal_score, ordinary_rows, print_native,
    odd_target, transformed, near_square_sample, optimal_word,
    recover_printed_junctions, parity, HOT
)


def bank():
    # Parity of the thirty literal truth values, vulnerable pair count.
    a = Counter({(0,0):1})
    for _ in range(15):
        b = Counter()
        for (s,k),n in a.items():
            b[s,k+1] += n
            b[s,k] += n
            b[1-s,k] += 2*n
        a = b
    assert sum(a.values())==2**30
    means = [sum(F(n*m*min(j,k),1<<59)
                 for (s,j),n in a.items() for (t,k),m in a.items()
                 if s^t==v) for v in (0,1)]
    assert min(means)>F(28171,10000)
    gap = min(means)-F(45,16)-F(60,30000)
    assert 2*gap**2/30**2 > F(15,10**9)
    print("exact conditional means",means,list(map(float,means)))


def cells(n,repeat):
    assert n>=3 and repeat>=68 and repeat%2==0
    for j in range(n):
        local = list(range(60*j+1,60*j+61))
        for t in range(repeat//2):
            bits = local[:]
            if t==0:
                bits[-1] = 60*((j+1)%n)+1
            elif t==1:
                bits[0] = 60*((j-1)%n)+60
            # All pairs are opposed except one in the second bank.
            defect = 2*(16+t%3)+1
            s = tuple(-v if i%2 and i!=defect else v for i,v in enumerate(bits))
            yield s
            yield tuple(-v for v in s)


def pivots(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()-1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return basis


def received_chart(masks,N,repeat):
    """Recover visible cell supports, their port pairs and the mask graph."""
    tally = Counter(masks)
    cores = sorted(m for m in tally if tally[m]==repeat-4)
    assert len(cores)>=3 and all(m.bit_count()==60 for m in cores)
    assert sum(cores)==(1<<N)-1 and 60*len(cores)==N
    assert all(a==b or a&b==0 for a in cores for b in cores)
    wires = defaultdict(list)
    for m,n in tally.items():
        if m in cores:
            continue
        assert n==2 and m.bit_count()==60
        own, = (i for i,a in enumerate(cores) if (a&m).bit_count()==59)
        wires[m^cores[own]].append(own)
    assert len(wires)==len(cores) and len(tally)==3*len(cores)
    seen = 0
    adj = defaultdict(set)
    ports = []
    for link,(u,v) in sorted(wires.items()):
        assert u!=v and (link&cores[u]).bit_count()==(link&cores[v]).bit_count()==1
        assert link.bit_count()==2 and not link&seen
        seen |= link
        adj[u].add(v)
        adj[v].add(u)
        ports.append(link)
    tour = [0]
    while len(tour)<len(cores):
        assert len(adj[tour[-1]])==2
        tour.append(min(adj[tour[-1]]-set(tour)))
    assert tour[0] in adj[tour[-1]]
    assert len(pivots(masks))==len(pivots(cores+ports))==2*len(cores)
    assert all(len(pivots(a&~m for a in cores+ports))==len(cores)*2-1 for m in tally)
    charts = []
    for j,u in enumerate(tour):
        v = tour[(j+1)%len(tour)]
        link, = (z for z in ports if z&cores[u] and z&cores[v])
        charts.append((cores[u],link))
    return charts


def law(chart,readings):
    # The two bits per cell are its core sum and its outgoing port sum.
    # Each factor uses only the preceding port and the two current bits.
    damage = Counter(readings)
    def cost(mask,value):
        return damage[mask,1-value]
    messages = {}
    for a0 in (0,1):
        distribution = {(a0,0):1}
        for i,(core,link) in enumerate(chart):
            prev = chart[i-1][1]
            updated = Counter()
            for (y,old),mass in distribution.items():
                for a,z in product((0,1),repeat=2):
                    d = cost(core,a)+cost(core^link,a^z)+cost(core^prev,a^y)
                    updated[z,d+old]+=mass
            distribution=updated
        for (end,d),m in distribution.items():
            if end==a0:
                messages[d]=messages.get(d,0)+m
    reference = Counter()
    for bits in product((0,1),repeat=2*len(chart)):
        record = {}
        for j,(core,link) in enumerate(chart):
            a,z = bits[2*j:2*j+2]
            record[core] = a
            record[core^link] = a^z
            record[core^chart[j-1][1]] = a^bits[2*j-1]
        reference[sum(record[m]^v for m,v in readings)] += 1
    assert reference==messages and sum(reference.values())==4**len(chart)
    return min(reference),max(reference),sum(HOT**d*n for d,n in reference.items())


def acquire(rows,names):
    # A majority vote on the sign-adjusted parity of each often repeated
    # pair. Every edge, including exchanged ones, has a strict majority.
    votes = defaultdict(Counter)
    for p,a,b in rows:
        i,j = sorted((names[abs(a)],names[abs(b)]))
        votes[i,j][1^(a<0)^(b<0)] += 1
    graph = defaultdict(list)
    for (i,j),v in votes.items():
        bit,n = v.most_common(1)[0]
        assert 2*n>sum(v.values())
        graph[i].append((j,bit))
        graph[j].append((i,bit))
    assigned = {}
    for i in range(len(names)):
        if i in assigned:
            continue
        assigned[i] = 0
        stack = [i]
        while stack:
            v = stack.pop()
            for u,b in graph[v]:
                if u not in assigned:
                    assigned[u] = assigned[v]^b
                    stack.append(u)
                assert assigned[u]^assigned[v]==b
    return sum(v<<i for i,v in assigned.items())


def ring(n,decorated):
    repeat = 68
    rng = Random(829+10*n+decorated)
    stars = list(enumerate(cells(n,repeat)))
    ordinary = ordinary_rows(stars)
    literal = print_native(ordinary,decorated)[2]
    hidden,_ = transformed([r for pack in literal for r in pack],rng)
    del literal,ordinary,stars
    source,kind,correspondence = recover_printed_junctions(hidden)
    assert kind==decorated
    checks = SignedFourChecks(source)
    loc = {v:i for i,v in enumerate(checks.sites)}
    N = len(loc)
    assert N==n*60
    signs = Counter(a for p in checks.slots for a in checks.slots[p])
    assert set(signs.values())=={repeat//2}
    masks = [sum(1<<loc[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    chart = received_chart(masks,N,repeat)
    target = odd_target(checks.model.rows,checks.pivots)
    full = (1<<N)-1
    recovered = acquire(source,loc)
    assert all(parity(m&recovered)==target>>j&1 for j,m in enumerate(masks))
    raw,indices = near_square_sample(masks,N,rng)
    assert len(raw)==len(indices)==(26*N+24)//25
    read = [(masks[j],(target>>j&1)^int(rng.randrange(1025)==0)) for j in indices]
    spectrum = law(chart,read)
    print("ring, decorated, P, sites, raw, independent rows, energy limits",n,decorated,len(masks),
          N,len(indices),len(pivots(m for m,_ in read)),spectrum[:2])

    def finish(x,write):
        word = optimal_word(source,{v:(x>>i)&1 for v,i in loc.items()})
        loss = literal_score(source,word)
        if write:
            native = _physical_word(hidden,source,kind,correspondence,word,loss)
            assert loss==literal_score(hidden,native)
        return loss

    # Same full *and* retained parity, opposite verifier decisions.
    basis = pivots(masks)
    cutoff = F(45,16)*len(masks)
    assert finish(recovered,True)==0
    for j in range(1,500):
        x = rng.getrandbits(N)
        for i in sorted(basis):
            x ^= parity(x&basis[i])<<i
        assert all(not parity(x&m) for m in masks)
        bad = recovered^x
        if min(finish(bad,False),finish(bad^full,False))>=cutoff:
            break
    else:
        raise AssertionError("missing literal regression")
    print('hidden, threshold, attempts, returned scores',len(hidden),cutoff,j,
          [0,finish(bad,True),finish(bad^full,True)])


def large_template():
    repeat = 59522
    n = 7
    # Regroup the 2 exchanged and 3 ordinary star patterns and their mates.
    signatures = Counter()
    for j in range(n):
        local = list(range(60*j+1,60*j+61))
        for t in range(5):
            bits = local[:]
            if t==0:
                bits[-1] = 60*((j+1)%n)+1
            if t==1:
                bits[0] = 60*((j-1)%n)+60
            defect = 2*(16+t%3)+1
            g = tuple(v if i%2==0 or i==defect else -v for i,v in enumerate(bits))
            copies = 1 if t<2 else len(range(t,repeat//2,3))
            signatures[g] += copies
            signatures[tuple(-v for v in g)] += copies
    assert sum(signatures.values())==repeat*n
    signs = Counter()
    masks = []
    for slots,copies in signatures.items():
        assert len(set(map(abs,slots)))==60
        assert all(x*y<0 for x,y in zip(slots[:30:2],slots[1:30:2]))
        for lit in slots:
            signs[lit] += copies
        masks.extend([sum(1<<(abs(x)-1) for x in slots)]*copies)
    assert set(signs.values())=={repeat//2} and len(signs)==120*n
    assert len(received_chart(masks,60*n,repeat))==n
    D = repeat*60
    print("compressed pivots, dimensions, full degree",len(masks),2*n,D)


if __name__=="__main__":
    bank()
    large_template()
    for decorated in (False,True):
        for n in (3,4):
            ring(n,decorated)
