"""Full numbered diagonal list on a linear restriction of genuine normalized tensors.

This generates the restriction from the clause chart. The receiver sees
only shuffled affine forms and the marker form. No global amplifier is printed.
"""
from collections import Counter
from itertools import product
from random import Random

from reading_both_charges_from_normalized_diagonals_alone import received
from shared_demand_sites_in_two_cubic_charge_graphs import Demands, direction
from two_injections_for_growing_cubic_charge_demands import Injections


def xor(values):
    acc = 0
    for v in values:
        acc ^= v
    return acc


def restricted(p,seed,*,fixed=None):
    rng = Random(seed)
    def fresh():
        return rng.getrandbits(159)
    def split(total,n):
        v = [fresh() for _ in range(n-1)]
        return v+[total^xor(v)]

    x = {1:fresh(),3:0,4:0,5:0,p.last:p.k}
    x[2] = x[1]
    for d in range(6,p.last):
        x[d] = fresh()
    pins = {p.last:p.k}
    if fixed is not None:
        # Separate physical positions can be driven by one constant input.
        assert set(fixed)<=set(p.source) and set(fixed.values())<={0,1}
        assert fixed.get(p.last,p.k)==p.k
        x.update(fixed)
        x[2] = x[1]
        pins.update(fixed)
    for seg in p.frees:
        for d,_ in seg:
            x[d] = fresh()
    if hasattr(p,"edge_bits"):
        free = 160
        for label,tags in p.edge_bits.items():
            u = [1<<(free+i) for i in range(len(tags)-1)]
            free += len(u)
            u.append(1^xor(u))
            x.update(zip(tags,u))
            for j,z in enumerate(p.prefix_bits[label],2):
                x[z] = xor(u[:j])

    specials,vertices = {},{}
    for q in (3,5):
        for e in p.edges:
            g = p.real[q,e]
            if (q,e) in p.shift:
                h = p.shift[q,e]
                d = p.pin[e[0]]
                law = {t:split(x[d]^1^t,q) if d not in pins or t==pins[d] else [0]*q
                       for t in range(2)}
                x.update((i,law[0][j]^law[1][j]) for j,i in enumerate(g))
                x.update((i,law[0][j]^law[1][(j+1)%q]) for j,i in enumerate(h))
                for j,i in enumerate(g):
                    for t in (0,1):
                        key = d,i,h[(j-t)%q]
                        specials[key] = [
                            ({d:s,i:int(col==j),key[2]:int((col-s+t)%q==j)},law[s][col])
                            for s in range(2) for col in range(q)]
            else:
                x.update(zip(g,split(1,q)))

        for v,es in p.inc.items():
            ports = [p.shift[q,e] if v==e[0] and (q,e) in p.shift else p.real[q,e] for e in es]
            sign = [direction(v,e) for e in es]
            atoms = [(a,b,(-sign[2]*(a*sign[0]+b*sign[1]))%q)
                     for a,b in product(range(q),repeat=2)]
            # Particular solution. Zero-marginal perturbations are unnecessary
            # for a valid restriction but reduce incidental aliases.
            masses = [xor(x[g[i]] for g,i in zip(ports,t)) for t in atoms]
            from check_protected_offsets_by_full_binary_prism_tensors import solve
            for vector in solve([sum(1<<r for r,t in enumerate(atoms) if t[j]==b)
                              for j in range(3) for b in range(q)],len(atoms)):
                coin = fresh()
                for i in range(len(atoms)):
                    if vector>>i&1:
                        masses[i] ^= coin
            for ids in product(range(q),repeat=3):
                if ids in atoms:
                    continue
                names = tuple(g[i] for g,i in zip(ports,ids))
                lookup = {}
                for t,w in zip(atoms,masses):
                    hit = tuple(int(i==a) for i,a in zip(ids,t))
                    lookup[hit] = lookup.get(hit,0)^w
                vertices[names] = lookup
    for (g,i),z in p.prefix.items():
        x[z] = xor(x[a] for a in g[:i+1])
    assert len(x)==p.n

    out = [f for j in range(1,p.n+1) for f in (x[j]^1,x[j])]
    for row in p.rows:
        names = tuple(map(abs,row))
        miss = tuple(int(i<0) for i in row)
        values = tuple(x[j] for j in names)
        if names in specials:
            law = {}
            for a,w in specials[names]:
                t = tuple(a[j] for j in names)
                law[t] = law.get(t,0)^w
        elif names in vertices:
            law = vertices[names]
        elif set(names)&{3,4,5}:
            free = [i for i,j in enumerate(names) if j>5 or j in (1,2)]
            if len(free)<2:
                law = {v:a for v,a in [(values,1)]} if not free else {
                    tuple(b if i==free[0] else z for i,z in enumerate(values)):
                      values[free[0]]^1^b for b in range(2)}
            else:
                # At most two unpadded bits; exactly one forbidden pair.
                assert len(free)==2
                law = {}
                for t in product(range(2),repeat=3):
                    if t==miss or any(t[i]!=0 for i in range(3) if i not in free):
                        continue
                    matching = [i for i in free if t[i]==miss[i]]
                    if matching:
                        i, = matching
                        law[t] = values[i]^t[i]^1
                    else:
                        law[t] = 1^xor(values[i]^miss[i]^1 for i in free)
        elif miss==(0,0,1):
            a,b,_ = values
            law = {(1,0,1):a,(0,1,1):b,(0,0,0):1^a^b}
        else:
            assert miss==(0,0,0)
            law = {bits:values[bits.index(1)] for bits in ((1,0,0),(0,1,0),(0,0,1))}
        assert not law.get(miss,0) and xor(law.values())==1
        assert all(xor(a for t,a in law.items() if t[i])==values[i] for i in range(3))
        for bits in product(range(2),repeat=3):
            if bits!=miss:
                out.append(law.get(bits,0))
    assert len(out)==p.L
    names = list(range(p.L))
    rng.shuffle(names)
    return [out[i] for i in names],x[2],names,x


def test(p,seed=20261231):
    forms,mark,names,x = restricted(p,seed)
    print("forms, distinct, kappa",len(forms),len(set(forms)),p.k,flush=True)
    kappa,terms,tokens,decision = received(forms,mark)
    assert kappa==p.k
    targets = {x[i]^b:(i,1-b) for i in range(6,p.last) for b in range(2)}
    old = [targets[forms[i]] for i,_ in terms]
    assert sorted(i for i,_ in old)==list(range(6,p.last))
    reverse = 1-old[0][1]
    assert all((b^reverse)==s for (_,b),(_,s) in zip(old,terms))
    if tokens:
        by_name = {x[j]:(label,i+6) for label,row in p.edge_bits.items()
                   for i,j in enumerate(row)}
        rows = []
        for row in tokens:
            keys = set()
            for i,side,name in row:
                label,j = by_name[forms[name]]
                assert j==old[i][0] and label[0]==side
                keys.add(label)
            key, = keys
            rows.append(key)
        assert set(rows)==set(p.edge_bits)
    for trial,(b,residues,kept) in enumerate(decision):
        assert b==trial
        assert residues==tuple((len(old)+p.k+b if reverse else -p.k-b)%q for q in (3,5))
        assert bool(kept)==(b==p.k or len(old)==14)
    print("sites, reversed, token rows, first terms, decision",
          len(terms),reverse,len(tokens),terms[:3],decision,flush=True)


if __name__=="__main__":
    for sign in (0,1):
        test(Demands(sign))
        test(Demands(sign,spread=14))
        test(Injections(sign))
