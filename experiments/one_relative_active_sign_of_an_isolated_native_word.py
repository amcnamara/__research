"""Verify the isolated circuit, its four-class marks, and noisy parity recovery."""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from one_free_and_two_pinned_classes_of_native_clauses import compile_monotone, failed


def nae(bits):
    return len(set(bits)) > 1


def circuit():
    # The first two inputs are the witness; the next two are the mask.
    gates = []
    def nor(a, b):
        gates.append((a,b))
        return len(gates)+5
    def neg(a):
        return nor(a,a)
    def both(a,b):
        return nor(neg(a),neg(b))
    def xor(a,b):
        neither = nor(a,b)
        return neg(nor(nor(a,neither), nor(b,neither)))
    ref = 5
    accept = both(1,neg(2))
    output = xor(both(1,3),both(2,4))
    rows = []
    for t,(a,b) in enumerate(gates,6):
        rows.extend(((a,b,t),(-t,-a,ref),(-t,-b,ref)))
    rows.append((accept,ref,ref))
    return gates, rows, (ref,3,4,output)


def monotone_rows(rows):
    positive = []
    appearances = defaultdict(list)
    names = []
    for row in rows:
        sites = []
        for lit in row:
            site = len(names)
            sites.append(site)
            names.append(lit)
            appearances[abs(lit)].append(site)
        positive.append(tuple(sites))
    size = len(names)
    links = []
    for group in appearances.values():
        for u,v in zip(group,group[1:]):
            same = (names[u] > 0) == (names[v] > 0)
            private = list(range(size,size+4))
            size += 4
            allsites = [u,v,*private] if same else [u,*private[:2],v,*private[2:]]
            left,right = allsites[:3],allsites[3:]
            for row in combinations(allsites,3):
                if list(row) not in (left,right):
                    positive.append(row)
            links.append((left,right))
    return positive,names,links,size


def compiler_test():
    gates,rows,marks = circuit()
    rows.extend((v,marks[0],-marks[0]) for v in marks)
    positive,names,links,size = monotone_rows(rows)
    types,raw,copies,segments = compile_monotone(positive,balance=False)
    assert max(Counter(abs(lit) for row in raw for lit in row).values()) <= 5
    probes=[copies[positive[j][0]][0] for j in range(len(rows)-len(marks),len(rows))]
    assert all(types[i]==0 for i in probes)
    for x0,x1,h0,h1,ref in product((0,1),repeat=5):
        values=[0,x0,x1,h0,h1,0]
        for a,b in gates:
            values.append(int(not(values[a] or values[b])))
        assert values[marks[-1]] == ((x0*h0)^(x1*h1))
        signed=[bit^ref for bit in values]
        active_word=[signed[abs(name)]^(name<0) for name in names]+[None]*(size-len(names))
        for left,right in links:
            orientation = active_word[left[0]]
            for side,spin in ((left,orientation),(right,1-orientation)):
                for i in side:
                    assert active_word[i] in (None,spin)
                    active_word[i]=spin
        accepted = x0==1 and x1==0
        assert all(nae(active_word[i] for i in row) for row in positive) == accepted
        printed = [None]*len(types)
        for old,refs in copies.items():
            for i in refs:
                printed[i]=active_word[old]
        for u,v,w,d in segments:
            spin = printed[u] if printed[u] is not None else printed[v]
            assert spin is not None and printed[u] in (None,spin) and printed[v] in (None,spin)
            printed[u]=printed[v]=printed[w]=spin
            printed[d]=(d+ref)%2
        assert all(bit is not None for bit in printed)
        assert (not any(failed(row,printed) for row in raw)) == accepted
        assert [printed[i]^ref for i in probes]==[0,h0,h1,(x0*h0)^(x1*h1)]
    return len(raw)


def exact_link_gate_controls():
    triples=set(combinations(range(6),3))-{(0,1,2),(3,4,5)}
    good=[w for w in product((0,1),repeat=6) if all(nae(w[i] for i in row) for row in triples)]
    assert good==[(0,0,0,1,1,1),(1,1,1,0,0,0)]
    for a,b,t,r in product((0,1),repeat=4):
        passed=nae((a,b,t)) and nae((1-t,1-a,r)) and nae((1-t,1-b,r))
        assert passed==((t^r)==(not ((a^r) or (b^r))))
    # Each relation on four coordinates up to complement, in all 16 switches.
    n=4
    top=(1<<n)-1
    for mask in range(1,1<<(1<<(n-1))):
        relation={j for j in range(1<<(n-1)) if (mask>>j)&1}
        relation|={x^top for x in relation}
        for y in range(top+1):
            result={x^y for x in relation}
            closed=all((a&b) in result and (a|b) in result for a in result for b in result)
            pairs=[(i,j) for i,j in combinations(range(n),2)
                   if all(((x>>i)^(x>>j))&1==0 for x in result)]
            partition={x for x in range(top+1) if all(((x>>i)^(x>>j))&1==0 for i,j in pairs)}
            assert closed == (result==partition)


def walsh(values):
    values=list(values)
    half=1
    while half<len(values):
        for start in range(0,len(values),2*half):
            for i in range(start,start+half):
                a,b=values[i],values[i+half]
                values[i],values[i+half]=a+b,a-b
        half*=2
    return values


def parity_controls():
    rng=Random(341)
    n=6
    for trial in range(80):
        witness=rng.randrange(1<<n)
        bad=set(rng.sample(range(1<<n),12))
        flip=(-1)**trial
        replies=[flip*(-1)**(((h&witness).bit_count()+(h in bad))%2) for h in range(1<<n)]
        assert walsh(replies)[witness]==flip*40
        # This independent list decoder has no access to witness parity signs.
        basis=[rng.randrange(1<<n) for _ in range(10)]
        subsets=[0]
        for h in basis:
            subsets += [s^h for s in subsets]
        words=[0]*len(subsets)
        for j in range(n):
            scores=walsh([0]+[replies[h^(1<<j)] for h in subsets[1:]])
            for i,score in enumerate(scores):
                words[i]|=int(score<0)<<j
        assert witness in words or witness^((1<<n)-1) in words


if __name__=='__main__':
    exact_link_gate_controls()
    print(f'{compiler_test()} printed rows checked on 32 choices of witness, reference and evidence.')
    parity_controls()
    print('4080 relation switches and 80 noisy parity profiles passed both decoder controls.')
