"""Read the signs of the recovered triples in their original shuffled coordinates."""
from collections import Counter
from itertools import combinations, product

from quotient_planes_in_anonymous_diagonal_forms import LINES,plus

BITS = tuple(product((0,1),repeat=3))


def values(q,s):
    """Decode any scoped affine combination into its truth set."""
    out = {}
    for t in BITS:
        for c in range(2):
            form = plus((0,) if c else (),*(q.cols[i] for i,b in zip(s,t) if b))
            out[form] = {v for v in BITS if (c+sum(a*b for a,b in zip(v,t)))%2}
    assert len(out)==16
    return out


def pad_corner(q,p):
    # Every direction involving at least two flips is private. Even when
    # the producer duplicated one missing corner, at most one of these
    # directions groups the absent and duplicated inputs together.
    lut = values(q,p.scope)
    options = set(BITS)
    for idx in (3,5,6,7):
        forms = p.atoms[idx]
        assert len(forms)==4
        small = [a for a in forms if q.repetitions.get(a,1)==1]
        if small:
            a, = small
            for b in forms:
                if a!=b:
                    options &= lut[plus(a,b)]
    x, = options
    return x


def double_corners(q,p,pads):
    # Two different excluded corners in the same bucket.
    lut = values(q,p.scope)
    options = {v for v in BITS if all(i not in pads or b==pads[i] for i,b in zip(p.scope,v))}
    for idx in range(1,8):
        if p.freq[idx]==2 and len(p.atoms[idx])==2:
            options &= lut[plus(*p.atoms[idx])]
    assert len(options)==2
    return options


def proposals(q,p):
    """Possible single omitted corner, allowing shared-axis substitutions."""
    out = set()
    assert max(map(len,p.atoms))<=4
    for pick in product(*p.atoms[1:]):
        if plus(*pick)!=(0,):
            continue
        selection = ((),)+pick
        found = {}
        for i,j,k in LINES:
            lit = q.literal.get(plus(selection[i],selection[j],selection[k]))
            if lit is not None:
                b = q.base[lit]
                found[b] = int(lit==b)
        if len(found)==3:
            out.add(tuple(found[i] for i in p.scope))
    assert out
    return out


def preliminary(q):
    pad, = [s for s,p in q.planes.items() if p.copies()>=7]
    zero = pad_corner(q,q.planes[pad])
    pads = dict(zip(pad,zero))
    known = {pad:set(BITS)-{zero}}
    unsure = {}
    for s,p in q.planes.items():
        if s==pad:
            continue
        assert p.copies() in (1,2)
        if p.copies()==2 and any(len(p.atoms[j])==2 for j in (3,5,6,7)):
            known[s] = double_corners(q,p,pads)
            continue
        candidates = proposals(q,p)
        (known if len(candidates)==1 else unsure)[s] = candidates
    return pads,known,unsure


def reconstruct(q):
    pads,known,unsure = preliminary(q)
    # Each unresolved pair which belongs to an ordinary OR is excluded
    # in the directions opposite the missing nonpadding corner.
    partner = {}
    seen = {}
    suspect = set()
    for s in unsure:
        a,b = [i for i in s if i not in pads]
        suspect.add((a,b))
    for s,g in known.items():
        if not set(s).isdisjoint(pads):
            continue
        v, = g
        seen.update(zip(s,v))
        for a,b in combinations(range(3),2):
            t = s[a],s[b]
            if t in suspect:
                val = 1-v[a],1-v[b]
                assert partner.setdefault(t,val)==val
    # Terminal leaf identified by a two-corner complement and absence
    # from every nonpadding scope. The marker is separately known.
    terminal = {}
    for s,g in known.items():
        if len(g)!=2:
            continue
        hidden = [i for i in s if i not in pads and i not in seen]
        if not hidden or q.base[q.marker] in s:
            continue
        a, = hidden
        z, = [i for i in s if i in seen]
        w, = [v for v in g if v[s.index(z)]==seen[z]]
        terminal[a] = w[s.index(a)]
    fixes = Counter()
    for s,c in unsure.items():
        a,b = (i for i in s if i not in pads)
        if (a,b) in partner:
            required = dict(zip((a,b),partner[a,b]))
            fixes["ordinary"] += 1
        else:
            required = {i:terminal[i] for i in (a,b) if i in terminal}
            assert required
            fixes["terminal"] += 1
        v, = [t for t in c if all(required.get(i,b)==b for i,b in zip(s,t))]
        known[s] = {v}
    return known,dict(fixes)


def decide(q,corners,bit):
    from check_one_numbered_demand_support_by_two_independent_eliminations import reader,tell
    from modular_transport_from_three_diagonal_bits import record
    from numbered_affine_partitions_of_demands import orientation
    from numbered_token_components_across_distinct_demand_sites import recover
    from shared_integer_from_numbered_cubic_tables import Space,totals

    pads,pos = orientation(q.marker,q.opposite,corners)
    rows = []
    tables = {}
    for s,g in corners.items():
        names = tuple(pos[i] for i in s)
        absent = {tuple(z^int(i!=pos[i]) for i,z in zip(s,v)) for v in g}
        for v in absent:
            rows.append(tuple(sorted((-i-1 if z else i+1) for i,z in zip(names,v))))
        record(tables,names,set(BITS)-absent)
    tables[(q.marker,)] = {(bit,)}
    equations,_,_ = reader(rows)
    known = tell(rows,{q.marker+1:bit,**{pos[i]+1:0 for i in pads}})
    spaces = {}
    for prime,(r,_) in equations.items():
        ids = tuple(sorted(i-1 for i in r if i!=-1 and i not in known))
        if spaces:
            assert ids==support
        support = ids
        f = Space(prime,retain=ids)
        f.add({() if j==-1 else (j-1,):w for j,w in r.items()})
        for i,b in known.items():
            f.add({(i-1,):1,():-b})
        spaces[prime] = f.signed(ids)
    signs = spaces[3][0]
    assert spaces[5][0]==signs
    totals_possible = totals(len(ids),spaces)
    literals = tuple((i,int(z==1)) for i,z in zip(ids,signs))
    if len(ids)>14:
        proof = recover(tables,literals,q.length)
        assert proof is not None
        bounds = proof.bounds
    else:
        bounds = 0,len(ids)
    survive = [x for x in totals_possible if bounds[0]<=x<=bounds[1]]
    return ids,spaces,totals_possible,bounds,survive
