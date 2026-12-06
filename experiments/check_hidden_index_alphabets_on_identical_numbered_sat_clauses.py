"""Independently certify two latent mask memberships under the same signed observations."""

from collections import defaultdict
from hashlib import file_digest, sha256
from itertools import product
from pathlib import Path
import sys
from struct import pack
from tempfile import TemporaryDirectory

import numpy as np

from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from folded_sat_degree_probe_on_512_distinct_partners import degree_inventory
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from reading_a_numbered_and_degree_from_folded_sat_clauses import UnequalArmSizes, packed_and_degree_word


def producer_witness():
    """Read a proof witness from the pinned fixture without changing its printing or RNG."""
    producer = degree_inventory.__code__
    nested = {code.co_name: code for code in producer.co_consts if hasattr(code, 'co_name')}
    homes, edges, triangles, final = {}, [], [], {}
    tracked = {producer, *(nested[name] for name in ('new', 'real_edge', 'add_triangle'))}

    def record(frame, event, value):
        code = frame.f_code
        if event != 'return' or code not in tracked:
            return
        data = frame.f_locals
        if code is nested['new']:
            homes[value] = data['h']
        elif code is nested['real_edge']:
            edges.append((*(data[key] for key in ('a','b','q','side','h','reverse')), value))
        elif code is nested['add_triangle']:
            triangles.append((data['root'], data['vertices']))
        else:
            final.update({key: data[key] for key in (
                'frames','swaps','axes','domain','domains','color','gauge','mask','canonical',
                'hub','ball','roots','index_anchors','original_indices','first_new','names','old','second')})

    old = sys.getprofile()
    sys.setprofile(record)
    try:
        packet = degree_inventory()
    finally:
        sys.setprofile(old)
    assert homes.keys() == final['mask'].keys() and len(homes) > 1000
    return packet, final, homes, edges, triangles


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1) & mask
    yield 0


def folded(word, domain):
    assert word & ~domain == 0
    return min(word, word ^ domain)


def memberships(mask, domains):
    return {key for key, domain in domains.items()
            if mask & ~domain == 0 and mask == folded(mask, domain)}


def check_printed_edges(witness, masks, homes, colors, edges, new_spokes):
    ds, axes = witness['domain'], witness['axes']
    gauge = witness['gauge']
    first_new = witness['first_new']
    installed = defaultdict(set)
    for a,b,q,side,h,reverse,pair in edges:
        if (a,b) in new_spokes:
            h = 0
        d = ds[h]
        active = 0
        for i in range(64):
            if (d >> i) & 1:
                bit = int((i & 2) == 0 and (i & 16) == 0) if q == 'and' else (i >> axes.index(q)) & 1
                if bit != side:
                    active |= 1 << i
        delta = masks[a] ^ masks[b]
        assert 0 < active < d and delta not in (0,d) and delta & active in (0,active)
        assert all(folded(masks[v],d) == folded(masks[v],ds[homes[v]]) for v in (a,b))
        def signed(v,flip):
            negative = (masks[v] != folded(masks[v],d)) ^ gauge[v] ^ flip
            return -v if negative else v
        expected = (signed(a,reverse), signed(b,reverse ^ (delta & active == 0)))
        assert expected == pair
        installed[(a,b)].update((pair,tuple(-v for v in pair)))
    keys = {(folded(mask,ds[homes[v]]), colors[v]) for v,mask in masks.items()}
    assert len(keys) == len(masks)
    appearances = 0
    for frame in witness['frames']:
        fresh = [abs(v) for v in frame if abs(v) >= first_new]
        ids = [colors[v] for v in fresh]
        assert len(ids) == len(set(ids))
        if len(fresh) != 60:
            assert all(c >= witness['original_indices'] for c in ids)
        for a,b in zip(frame[::2],frame[1::2],strict=True):
            if abs(a) >= first_new or abs(b) >= first_new:
                assert (a,b) in installed[(abs(a),abs(b))]
                appearances += 1
    return appearances


def exclusive_rival():
    packet, witness, homes, edges, triangles = producer_witness()
    d0,d1 = witness['domain']
    masks, colors = witness['mask'], witness['color']
    hub, ball = witness['hub'], witness['ball']
    roots = witness['roots']
    optional = sum(1 << i for i in range(64) if not (i & (2|16)))
    o0,o1 = d0 & optional, d1 & optional
    assert (o0.bit_count(),o1.bit_count(),(o0&o1).bit_count()) == (9,9,6)
    baseline = check_printed_edges(witness,masks,homes,colors,edges,set())
    altered = set(ball) | {hub}
    shifted = set().union(*(vs for root,vs in triangles if root == roots[1]))
    assert len(shifted) == 5
    for block in (witness['old'],witness['second']):
        axes = tuple(map(abs,block[0]))
        forbidden = {sum((v<0)<<j for j,v in enumerate(row)) for row in block if tuple(map(abs,row)) == axes}
        assert forbidden == {0,1}
    altered |= shifted
    base_keys = {(folded(m, witness['domain'][homes[v]]), colors[v])
                 for v,m in masks.items() if v not in altered}
    # The two right triangles must retain their chart and their signed differences.
    for new_root in subsets(o0&o1):
        shift = new_root ^ masks[roots[1]]
        changed = {v:masks[v]^shift for v in shifted}
        shifted_keys = {(folded(m,d1),colors[v]) for v,m in changed.items()}
        if len(shifted_keys) == len(shifted) and not (base_keys & shifted_keys):
            break
    else:
        raise AssertionError('no common root for the translated triangles')
    taken = base_keys | shifted_keys
    for new_hub in subsets(o0):
        if memberships(new_hub,witness['domains']) == {(0,0)} and (new_hub,colors[hub]) not in taken:
            break
    else:
        raise AssertionError('missing exclusive hub')
    changed[hub] = new_hub
    taken.add((new_hub,colors[hub]))
    leaf_slot = colors[ball[0]]
    assert set(colors[v] for v in ball) == {leaf_slot}
    used_centers = {new_hub, masks[roots[0]], new_root}
    choices = [m for m in subsets(o0) if m not in used_centers and (m,leaf_slot) not in taken]
    assert len(choices) >= 256
    new_colors = colors.copy()
    new_homes = homes.copy()
    for i,(a,b) in enumerate(zip(ball[:256],ball[256:],strict=True)):
        changed[a] = changed[b] = choices[i]
        new_colors[b] = 224
        new_homes[a] = new_homes[b] = 0
    new_masks = masks | changed
    assert all(min(colors[v],new_colors[v]) >= witness['original_indices'] for v in altered)
    assert set(new_colors.values()) == set(range(225))
    assert set(colors.values()) == set(range(224))
    spokes = {(a,b) for a,b,q,side,_,_,_ in edges
              if q == 'and' and side == 1 and a in {*roots,hub} and b in ball}
    assert len(spokes) == 1024 and all((hub,v) in spokes for v in ball)
    assert check_printed_edges(witness,new_masks,new_homes,new_colors,edges,spokes) == baseline
    rename = witness['names']
    def signed(v):
        return rename[v-1] if v>0 else -rename[-v-1]
    assert packet.frames == tuple(tuple(map(signed,f)) for f in witness['frames'])
    assert packet.swaps == tuple(witness['swaps'])
    assert packet.hub_domains == tuple(product(range(2),repeat=2))
    assert memberships(new_masks[hub],witness['domains']) == {(0,0)}
    assert len({folded(new_masks[v],d0) for v in ball}) == 256
    assert len(set(witness['index_anchors'])) == 222 and len(ball) == 512
    public_leaves = {signed(v) for v in ball}
    tags = {v:1<<j for j,v in enumerate(packet.index_anchors)}
    contacts = dict.fromkeys({packet.hub} | tags.keys() | public_leaves,0)
    paired = set()
    for frame in packet.frames:
        names = set(map(abs,frame))
        anchors_seen = sum(tags[v] for v in names & tags.keys())
        for v in names & contacts.keys():
            contacts[v] |= anchors_seen
        if packet.hub in names:
            paired.update(names & public_leaves)
    assert set(contacts.values()) == {(1<<222)-1} and paired == public_leaves
    fingerprint = sha256()
    for v in sorted(new_masks,key=signed):
        fingerprint.update(pack('<IQI',signed(v),folded(new_masks[v],witness['domain'][new_homes[v]]),new_colors[v]))
    print('225-index witness (received ID, folded mask, index) SHA256',fingerprint.hexdigest(),
          'exclusive hub',packet.hub,hex(new_hub),'replacement second root',hex(new_root),flush=True)
    duplicate = degree_inventory(duplicate=True)
    assert packet.frames == duplicate.frames and packet.swaps == duplicate.swaps
    assert duplicate.hub_domains == packet.hub_domains and duplicate.distinct_unindexed_partners == 511
    assert packet.distinct_unindexed_partners == 512
    print('Unchanged signed frames',len(packet.frames),'fresh checked edge occurrences per model',baseline,
          'signed proper draws',len(edges),'shifted triangle vertices',len(shifted),
          'underlying partners 512/511/256, hub memberships 4/4/1',flush=True)
    return packet


def rescore(path, word):
    # A sentinel catches any read outside the supplied source and private bits.
    values = np.full(word.anchor+word.private_bits.size+1,2,dtype=np.uint8)
    values[word.source_names] = word.source_bits
    values[word.anchor] = word[word.anchor]
    values[word.anchor+1:] = word.private_bits.ravel()
    rows = np.memmap(path,dtype='<i4',mode='r').reshape(-1,3)
    loss = 0
    for start in range(0,len(rows),30001):
        panel = rows[start:start+30001]
        names = np.abs(panel.astype(np.int64))
        assert np.all(names > 0)
        read = values[names]
        assert np.all(read <= 1)
        signed_values = np.where(panel>0,read,1-read)
        loss += int(np.count_nonzero(signed_values.sum(axis=1)==0))
    return len(rows),loss


def physical(packet):
    digests = ('5688fd1f0e0963183b75fc844e2a633d5446b55648e72b9cde86121a7ddb7df0',
               'a9f8f580fafb045da987a9eef25ea8c24a272c1b00de1c118bcb2bbb48738f68')
    with TemporaryDirectory(prefix='sat-folded-rival-') as folder:
        for decor,expected in enumerate(digests):
            path = Path(folder)/'native.i32'
            write_native(path,packet.ordinary(),bool(decor))
            with path.open('rb') as stream:
                assert file_digest(stream,'sha256').hexdigest() == expected
            read = packed_and_degree_word(path,alphabet=224,compare_separator=True)
            assert set(read.shared) == {packet.hub} and set(read.index_anchors) == set(packet.index_anchors)
            assert sorted(read.optional)==[9,40] and len(read.membership) == 522
            lengths = []
            for name,pair in read.words.items():
                for word,declared in pair:
                    n,cost = rescore(path,word)
                    assert cost == declared == (3 if name=='minority' else 0)
                    lengths.append(n)
            assert lengths == [len(packet.frames)*30*(25 if decor else 19)]*4
            try:
                packed_and_degree_word(path,alphabet=225)
            except ValueError as error:
                assert 'I-2' in str(error)
            else:
                raise AssertionError('the partial chart advertised an extra observed anchor')
            print('Digest',expected,'four complete words, scores 3/3 and 0/0;',sum(lengths),
                  'original clause evaluations',flush=True)


def unequal_physical():
    packet = degree_inventory(unequal=True)
    assert packet.indices == 224 and packet.hub_domains == ((1,0),)
    assert packet.distinct_unindexed_partners == 512
    hashes = ('edec5c4c5f2adf80005722f169560887fef8dcb1aa23db08675315b9dd1ca2ed',
              '27429aa771aeb4369f07eda36e59e3bd4951da0a64bbf97b6f3f9d67410515c7')
    with TemporaryDirectory(prefix='sat-folded-optional-') as folder:
        for decor,expected in enumerate(hashes):
            path = Path(folder)/'unequal.i32'
            assert write_native(path,packet.ordinary(),bool(decor)) == expected
            try:
                packed_and_degree_word(path,alphabet=224)
            except UnequalArmSizes as error:
                assert set(error.tight) == {packet.hub} and not error.conservative
                side,cap,actual = error.tight[packet.hub]
                measured = {s[side] for s in error.sizes}
                assert measured == {9,12} and {s[1-side] for s in error.sizes} == {37,40}
                assert (cap,actual,(1<<max(measured))-1) == (511,512,4095)
            else:
                raise AssertionError('no uniform small-arm cap exists on this print')
            native = PackedNative(path)
            sites = {abs(v) for _,a,b in native.raw.rows for v in (a,b)}
            ext = named_two_sat(sites,[(a,b) for p,a,b in native.raw.rows if p>0])
            assert ext is not None
            word,claimed = native.word(ext,0)
            n,cost = rescore(path,word)
            assert claimed == cost == 0
            print('Unequal-arm fixed-I digest',expected,'root exclusive: 512 against 4095;',
                  n,'native clauses in a passing word',flush=True)


if __name__ == '__main__':
    physical(exclusive_rival())
    unequal_physical()
