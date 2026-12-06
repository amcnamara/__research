"""Classify the possible hub products on one fixed, signed retained SAT presentation."""

from itertools import product

from check_hidden_index_alphabets_on_identical_numbered_sat_clauses import (
    check_printed_edges, folded, memberships, producer_witness, subsets,
)


def make_model(data, homes, edges, triangles, wanted, alphabet):
    before, colors = data['mask'], data['color']
    original = data['original_indices']
    hub, roots = data['hub'], data['roots']
    leaves = data['ball']
    signed_products = data['domains']
    ids = ((0,0),(1,0),(0,1),(1,1))
    ds = tuple(signed_products[key] for key in ids)
    used = sorted(wanted)
    if alphabet == 224 and len(used) < 2:
        raise ValueError('one product has at most 511 proper neighbors')
    charts = (ids.index(used[0]),ids.index(used[1] if alphabet==224 else used[0]))
    live = [ds[h] & sum(1<<i for i in range(64) if i&18==0) for h in charts]
    triangle_sites = [set().union(*(vs for root,vs in triangles if root==r)) for r in roots]
    assert len(triangle_sites[0]) == len(triangle_sites[1]) == 5 and not triangle_sites[0]&triangle_sites[1]
    changed = {hub,*leaves,*triangle_sites[0],*triangle_sites[1]}
    assert all(colors[v]>=original for v in changed)
    new_masks,new_colors,new_homes = before.copy(),colors.copy(),homes.copy()
    taken = {(folded(m,ds[homes[v]]),colors[v]) for v,m in before.items() if v not in changed}
    for group,sites in enumerate(triangle_sites):
        root = roots[group]
        for target in subsets(live[group] & ds[group]):
            shift = target ^ before[root]
            proposals = {v:before[v]^shift for v in sites}
            new_keys = {(folded(m,ds[group]),colors[v]) for v,m in proposals.items()}
            if len(new_keys)==len(sites) and not taken & new_keys:
                taken |= new_keys
                new_masks.update(proposals)
                break
        else:
            raise AssertionError('no feasible translated root')

    for mask in subsets(live[0]&live[1]):
        if (mask,colors[hub]) not in taken and memberships(mask,signed_products)==wanted:
            new_masks[hub] = mask
            new_homes[hub] = charts[0]
            taken.add((mask,colors[hub]))
            break
    else:
        raise AssertionError('no optional hub with the requested exact membership')

    exclude = {new_masks[v] for v in (*roots,hub)}
    leaf_slot = colors[leaves[0]]
    if alphabet==225:
        candidates = [m for m in subsets(live[0]) if m not in exclude and (m,leaf_slot) not in taken]
        assert len(candidates)>=256 and charts[0]==charts[1]
        for j,v in enumerate(leaves):
            new_masks[v] = candidates[j%256]
            new_homes[v] = charts[0]
            if j>=256:
                new_colors[v] = 224
    else:
        for group in range(2):
            candidates = [m for m in subsets(live[group]) if m not in exclude and (m,leaf_slot) not in taken]
            assert len(candidates)>=256
            for v,m in zip(leaves[256*group:256*(group+1)],candidates[:256],strict=True):
                new_masks[v] = m
                new_homes[v] = charts[group]
                taken.add((m,leaf_slot))

    new_spokes = {}
    for j,v in enumerate(leaves):
        for a in (hub,roots[j//256]):
            new_spokes[a,v] = charts[j//256]
    local = data | {'domain':ds}
    checks = check_printed_edges(local,new_masks,new_homes,new_colors,edges,new_spokes)
    assert set(new_colors.values()) == set(range(alphabet))
    count = len({folded(new_masks[v],ds[new_homes[v]]) for v in leaves})
    assert count == (512 if alphabet==224 else 256)
    assert memberships(new_masks[hub],signed_products) == wanted
    return checks,count


def main():
    packet, data, homes, edges, triangles = producer_witness()
    choices = ({0},{1},{0,1})
    rectangles = {frozenset(product(a,b)) for a,b in product(choices,repeat=2)}
    assert len(rectangles)==9 and len(packet.frames)==4204
    # On this fixed four-product old presentation, all charts exclude the same
    # maximum label from canonical spellings. Only the two missing-coordinate
    # projections of a support can affect its nonempty chart membership.
    realized,terms = {},0
    for alphabet in (224,225):
        realized[alphabet] = set()
        for wanted in rectangles:
            if alphabet==224 and len(wanted)==1:
                continue
            checks,_ = make_model(data,homes,edges,triangles,wanted,alphabet)
            terms += checks
            realized[alphabet].add(wanted)
    assert len(realized[224])==5 and realized[225]==rectangles
    print('Possible nonempty product memberships at 224 and 225',len(realized[224]),len(realized[225]),
          'genuine signed configurations',sum(map(len,realized.values())),
          'full fresh-pair occurrence checks',terms)


if __name__=='__main__':
    main()
