"""Price a uniform bank per regularizer sheet and check both entire numbered prints."""

from collections import Counter
from hashlib import sha256
from itertools import product
from random import Random

import numpy as np

from check_exact_port_projections_of_five_use_rainbow_blocks import coupled_count
from check_exactly_five_uses_on_the_signed_rainbow_sat_promise import POSITIVE, NEGATIVE
from check_sat_loss_at_five_row_junctions import print_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from exactly_five_uses_for_sat_with_a_signed_rainbow_witness import compile_five, five_block


def price(rows, bits):
    return sum(not any(bits[abs(l)] != (l < 0) for l in row) for row in rows)


def fixed_templates():
    edges,rows = five_block()
    templates = []
    bank_words = (15,18,0)
    for coord in range(3):
        by_color = []
        for c,q in enumerate(bank_words):
            def rank(u):
                return (u[coord]-c)%3

            bits = [0]+[int(rank(u)<rank(v)) for u,v in edges]
            assert price(rows,bits) == 0
            blocked = set()
            for j,(u,v) in enumerate(edges[108:138]):
                bit = (q >> (j%5)) & 1
                bits[109+j] = bit
                losing = v if bit else u
                if rank(losing)==0:
                    blocked.add(losing)
            for i,(u,v) in enumerate(edges[138:],139):
                if u in blocked and rank(v)==1:
                    bits[i] = 0
            assert price(rows,bits) == len(blocked) == (2,1,1)[c]
            by_color.append(bits)
        assert all(any(x) for x in zip(*(b[1:] for b in by_color),strict=True))
        templates.append(by_color)
    return templates[0]


def bank_lower_bound():
    import networkx as nx
    edges, _ = five_block()
    graph = nx.Graph(edges[:108])
    maxima = [set(a) for a in nx.find_cliques(nx.complement(graph))]
    costs = []
    for q in range(32):
        bad = {v if q >> (j%5)&1 else u for j,(u,v) in enumerate(edges[108:138])}
        costs.append(9-max(len(s-bad) for s in maxima))
    # Per five copies of an old row, three copies of each missing bit must be paid.
    values = [sum(costs[q] for q in qs)+3*(5-(qs[0]|qs[1]|qs[2]).bit_count())
              for qs in product(range(32),repeat=3)]
    assert min(values)==4
    return Counter(values)


def regularizer(image):
    raw = tuple(image.clauses())
    regular, copies = regularize_five(raw)
    back = {n:k for k,n in copies.items()}
    degree = Counter(abs(lit) for row in raw for lit in row)
    retained = Counter()
    padding = Counter()
    for row in regular:
        decoded = [back[abs(lit)] for lit in row]
        sheets = tuple((s,i) for _,s,i in decoded)
        if len(set(sheets)) == 1:
            retained[sheets[0],tuple(v if l>0 else -v for l,(v,_,_) in zip(row,decoded,strict=True))] += 1
            continue
        assert all(l>0 for l in row)
        (v,s,i),(w,t,j),(u,h,k) = decoded
        assert v==w==u and (s,t,h)==(0,1,2) and (k-i)%5 == 2*(j-i)%5
        padding[v,i,(j-i)%5] += 1
    assert retained == Counter(((s,i),r) for s,i in product(range(3),range(5)) for r in raw)
    assert padding == Counter((v,i,d) for v,n in degree.items() for i in range(5) for d in range(5-n))
    assert set(Counter(abs(lit) for row in regular for lit in row).values())=={5}
    return raw,regular,copies


def glued_word(image, copies):
    local = fixed_templates()
    bits = {}
    for names in image.names:
        for s,word in enumerate(local):
            for v,b in zip(names,word[1:],strict=True):
                for i in range(5):
                    n = copies[v,s,i]
                    assert bits.setdefault(n,b)==b
    return bits


def restrictions(image, raw, regular, copies):
    solutions = [dict(enumerate(b)) for b in product(range(2),repeat=6)
                 if all(sum(b[v] for v in row)==1 for row in image.source)]
    assert len(solutions)==3
    words = []
    one_layer = []
    for j in range(5):
        arcs = image.honest_arcs(solutions[j//3])
        b = {v:int((a-j)%3 < (c-j)%3) for v,(a,c) in arcs.items()}
        one_layer.append(b)
        assert price(raw,b)==0
    assert len({bytes(b[i] for i in sorted(b)) for b in one_layer}) == 5
    arcs = image.honest_arcs(solutions[0])
    plus = {v:int(a<c) for v,(a,c) in arcs.items()}
    for chosen in range(3):
        word = {}
        for (v,s,i),n in copies.items():
            word[n] = (one_layer[i][v] if s==chosen else plus[v]^int(s==(chosen+1)%3))
        assert price(regular,word)==0
        words.append(word)
    # Fifteen individually perfect boundaries can make five positive padding rows fail.
    bits = one_layer[0]
    ports = [v for banks in image.interfaces.values() for bank in banks for v in bank]
    p = next(v for v in ports if bits[v]==0)
    site = {n for (v,s,i),n in copies.items() if v==p}
    pin = [row for row in regular if all(l in site for l in row)]
    assert len(pin)==5 and all(len(set(r))==3 for r in pin)
    constant = {n:bits[v] for (v,_,_),n in copies.items()}
    assert price(pin,constant)==5
    print("one-sheet port projection per sheet",coupled_count(image.source)**5,
          "five simultaneous words, obstructed repeated port",p,flush=True)
    return words


def switched(rows, words, seed):
    rng = Random(seed)
    labels = list(range(1,1+max(abs(l) for row in rows for l in row)))
    rng.shuffle(labels)
    mapped = {v:n*rng.choice((-1,1)) for v,n in enumerate(labels,1)}
    data = [tuple(mapped[abs(l)]*(1 if l>0 else -1) for l in r) for r in rows]
    data = [tuple(rng.sample(row,3)) for row in data]
    rng.shuffle(data)
    candidates = [{abs(mapped[v]):b^(mapped[v]<0) for v,b in w.items()} for w in words]
    signs = Counter(l for row in data for l in row)
    majority = {n:int(signs[n]>signs[-n]) for n in labels}
    return data,[majority,*candidates]


def native_scores(rows, words, decorated):
    anchor,last,blocks = print_native(rows,decorated)
    # Build a separate integer-addressed complete word for each announced source word.
    full = np.zeros((len(words),last+1),dtype=np.uint8)
    for i,bits in enumerate(words):
        assert set(bits)==set(range(1,anchor))
        full[i,1:anchor] = [bits[v] for v in range(1,anchor)]
    width = 4 if decorated else 3
    sections = np.arange(anchor+1,last+1).reshape(len(rows),3*width+1)
    numbered = np.asarray(rows,dtype=np.int32)
    for i in range(len(words)):
        prior = np.zeros(len(rows),dtype=np.uint8)
        for j in range(3):
            l = numbered[:,j]
            truth = full[i,np.abs(l)] ^ (l<0)
            end = prior|truth
            start = j*width
            full[i,sections[:,start]] = end
            full[i,sections[:,start+1]] = 1
            full[i,sections[:,start+2]] = 1
            if decorated:
                full[i,sections[:,start+3]] = 1-prior
            prior = end
    costs = np.zeros(len(words),dtype=np.int64)
    for k in range(0,len(blocks),500):
        literal = np.asarray(blocks[k:k+500],dtype=np.int32).reshape(-1,3)
        costs += np.sum(np.all(full[:,np.abs(literal)] == (literal<0),axis=2),axis=1)
    assert list(costs)==[price(rows,w) for w in words]
    return tuple(map(int,costs)), tuple(sha256(w[1:]).hexdigest()[:16] for w in full), sum(map(len,blocks))


def run():
    print("minimum among shared banks, 32768 triples",min(bank_lower_bound()),flush=True)
    cube = fixed_templates()
    assert len(cube) == 3
    for i,old in enumerate((POSITIVE,NEGATIVE)):
        image = compile_five(old)
        raw, regular, copies = regularizer(image)
        m = len(old)
        assert len(regular)==11175*m and len(copies)==6705*m
        word = glued_word(image,copies)
        assert price(regular,word)==20*m
        words = [word]
        if i==0:
            words += restrictions(image,raw,regular,copies)
        prior = min(sum(sum(b[v] for v in r)!=1 for r in old) for b in product(range(2),repeat=6))
        assert prior==(0,2)[i] and 15*prior<=20*m
        for decorated in (False,True):
            data,candidates = switched(regular,words,157+2*i+decorated)
            q=price(data,candidates[0])
            assert q==540*m and q*16 < len(regular)
            costs,digests,n = native_scores(data,candidates,decorated)
            print("old optimum, decorated, physical clauses, complete costs and word hashes",
                  prior,decorated,n,costs,digests,flush=True)


if __name__ == "__main__":
    run()
