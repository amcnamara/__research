"""Read selector-driven packets and the controls on the full three-variable writer."""
from collections import Counter
from itertools import product
from random import Random
import sys

from check_shuffled_kernels_across_fixed_selector_headers import (
    Printed, Support, packet, header, footprint, torus, extend, assignment, choices)
from check_activations_across_two_affine_arms_on_true_clause_inputs import hybrid
from both_demand_kernels_without_color_or_link_indices import three, five
from exact_normalized_diagonals_by_three_block_marginals import marginals
from one_pair_of_signed_demand_matrices_for_every_formula_size import mux, pin
from reading_fixed_activation_headers_on_numbered_demands import locate


def tiny(query,balanced):
    rows = [tuple(-(i+3) if b else i+3 for i,b in enumerate(bits))
            for bits in product(range(2),repeat=3) if any(bits)]
    rows.extend([(-1,2,3),(1,-2,3),(-6,3,4)])
    for i in (0,1):
        live = 7+5*i
        rows.extend(pin(live,int(i==query),balanced))
        for bit in (0,1):
            c,z = live+1+bit,live+3+bit
            rows.extend(pin(c,bit,balanced))
            rows.extend(mux(z,live,c))
    forms = marginals(rows)
    h = Counter(forms)
    t = forms[1]
    assert set(forms)=={0,1,t,t^1}
    assert h[t]==h[t^1]==12+6*int(query is not None)
    assert all(forms[2*(10+5*i+b)-1]==(t^1 if i==query else b)
               for i in (0,1) for b in (0,1))
    assert locate(h).query==(query is not None)
    print("header",balanced,query,len(rows),len(forms),h)


def acquire(h,joiner):
    # All the words from the header and the tested packets share one basis.
    info = locate(h)
    assert info.variables==3 and info.query
    y = info.event
    h[y] = h[y^1] = 4
    stats,rows = {},{3:[],5:[]}
    for q,f in ((3,three),(5,five)):
        f(h,joiner=joiner,stats=stats,packet_rows=rows[q])
    marker, = stats["marker_shifts"]
    assert marker&-2==y
    return marker^1,rows


def genuine(mode,fixed,joiner):
    host = Support.small(3)
    no = Printed(host,255,2,mode=mode,fixed=fixed)
    # Find the two formula coordinates which can affect this fixed prefix.
    active = [j for j,c in enumerate(host.clauses)
              if all(int(t<0)==b for t,b in zip(c[:2],fixed,strict=True))]
    assert len(active)==2
    cases = [255^(1<<j) for j in active]+[255]
    for mask in cases:
        p = Printed(host,mask,2,mode=mode,fixed=fixed)
        if mask!=255:
            footprint(p,no,mode=="balanced")
        rng = Random(9400+sum(fixed))
        ctrl = {i:rng.getrandbits(159) for i in range(1,p.start)}
        h,events = header(p,ctrl)
        # Both potential activations, all six live and earlier gates.
        selected = set(p.gates) | set(sorted(set(p.pins))[-8+j] for j in active)
        chosen = []
        for i,(q,s,_) in enumerate(p.packets):
            if s[0] in selected:
                chosen.append(i)
                shift = packet(p,s,events)
                h.update(torus(q,shift,p,ctrl,rng))
                for t in shift:
                    if 6<=abs(t)<p.last:
                        h[ctrl[abs(t)]] = h[ctrl[abs(t)]^1] = 61
        assert len(chosen)==8
        items = list(h.items())
        rng.shuffle(items)
        positive,rows = acquire(dict(items),joiner)
        assert positive==ctrl[1] and [len(rows[q]) for q in (3,5)]==[5,3]
        print("received",mode,fixed,mask,chosen,sum(h.values()),len(h))
        for b in (0,1):
            raw,_ = p.substitute(b)
            a = hybrid(raw,chosen,ctrl,rows,b)
            options = list(choices(a))
            assert len(options)==int(mask==cases[b])
            for d in options:
                assert tuple(x+1 for x in d)==host.unamplified(
                    mask,(*fixed,b),2,b,fixed=fixed)
                _,cost = extend(p,b,assignment(a.groups,d))
                assert cost==p.sizes()[1]


if __name__=="__main__":
    for mode,fixed in (("balanced",(0,0)),("single",(1,1))):
        genuine(mode,fixed,sys.argv[1])
    for balanced in (False,True):
        for j in (None,0,1):
            tiny(j,balanced)
