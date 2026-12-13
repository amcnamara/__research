"""Both measured signs, with and without a cheaper alternative to a published shift."""
from itertools import product

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_field_anchors_on_tied_prism_rows import SmallTable
from decode_affine_prism_by_all_incident_lines import AffineDecoder
from deterministic_tensor_lists_for_affine_prism_votes import BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import LinearForms
from near_uniform_protected_syndromes_by_affine_sampling import Field
from paired_prism_with_a_public_short_syndrome_shift import PublicShift, pack


def instance(o,h,v,yes,sign,k):
    # Keep o, and on YES the mode difference h, as the only generators.
    pos = list(zip(o,h,v,strict=True))
    y = 1<<pos.index((1,0,sign))
    default = 1<<pos.index((0,1,1))
    groups = {(i,j):[] for i in range(2) for j in range(2)}
    for i,(a1,a2,_) in enumerate(pos):
        groups[a1,a2*yes].append(i)
    checks = [1<<i for i in groups[0,0]]
    for key in ((1,0),(0,1),(1,1)):
        c = groups[key]
        checks.extend((1<<i)|(1<<j) for i,j in zip(c,c[1:]))
    if yes:
        checks.append(sum(1<<groups[key][0] for key in ((1,0),(0,1),(1,1))))
    assert len(checks)==len(pos)-1-yes
    packed = pack(v)
    target = sum(((x&packed).bit_count()%2)<<j for j,x in enumerate(checks))
    return PublicShift(len(v),checks,target,y,Field(4).triples(len(v)),default,extra=8,k=k)


def two_shells(dest,t):
    rng = np.random.default_rng(2082)
    x = np.zeros_like(dest)
    support = np.flatnonzero(dest)
    x[rng.choice(support,len(support)//2,replace=False)] = 1
    x[rng.choice(np.flatnonzero(1-dest),t-(len(support)+1)//2,replace=False)] = 1
    assert max(x.sum(),(x^dest).sum())==t
    return x


def one(yes,sign):
    table = SmallTable()
    a = AffineDecoder(Field(4),2,2,table)
    dec = FieldAnchors(a,BinaryLists(LinearForms(4),1),list(range(4)),2,3)
    o = a.encode(table.words[2,1])
    h = a.encode(table.words[0,2])
    v = a.encode([x if i<12 else 0 for i,x in enumerate(table.words[0,2])])
    assert sum(o)==sum(x^y for x,y in zip(o,h))==1440
    assert sum(v)==sum(x^y for x,y in zip(v,h))==600
    model = instance(o,h,v,yes,sign,2432)
    m = model.layout
    assert m.size==8*m.t
    rows = rows_of(m)
    lift = lambda bits: np.frombuffer(model.lift(bits),dtype=np.uint8)
    odd = lift(pack(o))
    assert odd[m.marker] and not any(syndrome(rows,odd))
    switch = lift(pack(h))
    assert (not any(syndrome(rows,switch)))==yes and not switch[m.marker]
    assert min(odd.sum(),(odd^switch).sum())>2*m.t
    public = lift(pack(v))
    assert public.sum()<=m.t and public[m.marker]==sign
    assert syndrome(rows,public)==model.shift and any(model.shift)
    alternative = public ^ switch
    assert (syndrome(rows,alternative)==model.shift)==yes
    assert alternative.sum()<public.sum()
    dest = alternative if yes else public
    charged = dest[model.first_site:m.finish].reshape(-1,3)
    assert np.all(charged==[1-yes,1-yes,0])
    x = two_shells(dest,m.t)
    s = syndrome(rows,x)
    tests = model.observed(s)
    assert len(tests)==19456
    assert (sum(tests)/len(tests)<.35)==yes
    print("alternative, sign, N, t, odd, known, selected, observed",
          yes,sign,m.size,m.t,odd.sum(),public.sum(),dest.sum(),sum(tests))
    # Check the selected symmetry on all three boundary positions, and
    # exchange the very first and very last observed ternary row.
    sites = [model.first_site,m.finish-3]
    other = x.copy()
    for j in range(3):
        other[sites[0]+j],other[sites[1]+j] = x[sites[1]+j],x[sites[0]+j]
    swapped = model.observed(syndrome(rows,other))
    assert swapped==tests[-1:]+tests[1:-1]+tests[:1]
    assert (other^dest).sum()==(x^dest).sum()
    del other
    # Neither short lift of the pair is supplied to the entry.
    result = model.verify(s,dec)
    assert result is not None
    mode,beta,l,r = result
    assert beta==sign and mode==1-yes
    left,right = (np.frombuffer(w,dtype=np.uint8) for w in (l,r))
    assert max(left.sum(),right.sum())<=m.t
    assert syndrome(rows,left)==s and syndrome(rows,left^right)==model.shift
    print("verified",mode,beta,left.sum(),right.sum(),dict(dec.log))


if __name__=="__main__":
    for available,bit in product((True,False),(1,0)):
        one(available,bit)
