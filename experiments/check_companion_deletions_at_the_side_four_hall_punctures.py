"""A three-stage aligned-hole certificate and raw two-block Hall report changes."""

from collections import Counter
from itertools import combinations, permutations

from check_nine_constant_runs_for_a_side_four_hall_witness import certified_selector, children
from check_positive_permission_lattices_for_the_side_four_hall_clique import FULL, word_catalogue


STAGES = (
    (0x7f77, 0xff77, 0xf777, 0xff33, 0xff55, 0xff66),
    (0x1f77, 0x3f77, 0x3f37, 0x2f77, 0x6f77, 0x6f76),
    (0x1777, 0x3777, 0x3377, 0x2777, 0x6777, 0x6767),
)


def prices(needs, width):
    """All legal named reports may be attacked at any variable edge needed by that report."""
    labels = []
    value = []
    for g in range(1 << width):
        here = {w for w, required in needs.items() if required & ~g == 0}
        labels.append(here)
        value.append(min((1 + max(value[g ^ bit] for bit in edges(needs[w])) for w in here), default=0))
    return labels, value


def edges(g):
    while g:
        bit = g & -g
        yield bit
        g ^= bit


def connected(group):
    reached = {group[0]}
    while True:
        more = reached | {a for a in group if any(not a & ~b or not b & ~a for b in reached)}
        if more == reached:
            return len(reached) == len(group)
        reached = more


def transports():
    seen = set()
    for rows in permutations(range(4)):
        for cols in permutations(range(4)):
            for swap in (False,True):
                idx = [4*b+a if swap else 4*a+b for a in rows for b in cols]
                def change(g):
                    return sum(1 << v for i,v in enumerate(idx) if g >> i & 1)
                root = change(0xff77)
                if root not in seen:
                    seen.add(root)
                    yield root, tuple(tuple(map(change,group)) for group in STAGES)
    assert len(seen) == 48


def local_evidence():
    words, masks = word_catalogue()
    needs = dict(zip(words,masks,strict=True))
    menu, val = prices(needs,16)
    assert val[FULL] == 8 and {val[FULL^e] for e in edges(FULL)} == {7}
    for root, stage in transports():
        old_common = set()
        for i, group in enumerate(stage):
            assert len(set(group)) == 6 and connected(group) and all(v & ~root == 0 for v in group)
            common = set.intersection(*(menu[v] for v in group))
            assert len(common) == (1 if i < 2 else 0)
            if root == 0xff77:
                assert common == ({124},{244},set())[i]
            for g in group:
                assert val[g] == 6-i and old_common.isdisjoint(menu[g])
                if i:
                    assert any(g & ~older == 0 for older in stage[i-1])
            old_common = common
    replies = Counter()
    for g, legal in enumerate(menu):
        for w in legal:
            h = max((g^e for e in edges(needs[w])),key=val.__getitem__)
            assert w not in menu[h] and val[h] >= val[g]-1
            replies['last' if not menu[h] else 'tight' if val[h]==val[g]-1 else 'slack'] += 1
    assert replies == {'last':10568,'tight':53688,'slack':17664}
    perfect = [sum(1 << (4*i+j) for i,j in enumerate(perm)) for perm in permutations(range(4))]
    # Exhaust the possible sets of expensive punctures after the simultaneous-deletion lemma.
    blockers = 0
    for heavy in range(FULL+1):
        hits = all(g & heavy for g in masks)
        assert bool(hits) == any(m & ~heavy == 0 for m in perfect)
        blockers += bool(hits)
    _,rank = certified_selector()
    high = sum(e for e in edges(FULL) if rank[FULL^e] >= 8)
    assert any(m & ~high == 0 for m in perfect)
    print('Aligned placements, certified masks per placement, companion responses and hitting sets',
          48, sum(map(len,STAGES)), dict(replies), blockers, flush=True)


def two_block_legal(word):
    rows = [i for i in range(4) if word >> i & 1]
    cols = [j for j in range(4) if word >> (4+j) & 1]
    required = 0
    for i in rows:
        for j in cols:
            if i//2 < j//2:
                return None
            if i//2 == j//2:
                required |= 1 << (4*(i//2)+2*(i%2)+j%2)
    return required


def extract(word):
    tag = min(i for i in range(4) if word >> i & 1)//2
    local = (word >> (2*tag) & 3) | ((word >> (4+2*tag) & 3) << 2)
    assert local.bit_count() >= 3
    return tag, sum(list(edges(local))[:3]), local.bit_count()


def two_block_control():
    needs = {}
    for chosen in combinations(range(8),5):
        w = sum(1<<i for i in chosen)
        required = two_block_legal(w)
        if required is not None:
            needs[w] = required
    legal, value = prices(needs,8)
    local = {}
    for chosen in combinations(range(4),3):
        w = sum(1<<i for i in chosen)
        local[w] = sum(1<<(2*i+j) for i in range(2) for j in range(2) if w>>i&1 and w>>(2+j)&1)
    local_menu, local_value = prices(local,4)
    local_choice = (0,0,0,13,0,7,0,7,0,0,11,11,14,7,11,7)
    table = []
    levels = []
    counted = Counter()
    for g, menu in enumerate(legal):
        left,right = g&15,g>>4
        assert value[g] == local_value[left]+local_value[right]
        for w in menu:
            tag,name,size = extract(w)
            assert name in local_menu[(left,right)[tag]]
            counted[bool(local_menu[left])+bool(local_menu[right]),size] += 1
        a,b = local_choice[left],local_choice[right]
        default = (a&3)|((a>>2)<<4)|12 if a else ((b&3)<<2)|((b>>2)<<6)|48 if b else 0
        name = {0xf3:220, 0x33:244}.get(g,default)
        assert (name in menu) if menu else (name == 0)
        table.append(name)
        levels.append(max([1]+[levels[h]+(table[h]!=name) for h in children(g) if legal[h]]) if menu else 0)
    assert counted == {(2,3):288,(1,3):224,(2,4):36,(1,4):28}
    assert value[-1] == max(levels) == 6
    chain = [0xff,0xf3,0xb3,0x33,0x23]
    reports = [table[g] for g in chain]
    assert [extract(w)[0] for w in reports] == [0,1,0,1,0]
    assert extract(table[0xf3])[2] == 4
    assert local_value[3] == 1 and local_value[2] == 0
    assert all(not b & ~a for a,b in zip(chain,chain[1:]))
    print('All raw reports, overfull reports, exact runs and a repeated-return chain',
          sum(counted.values()), counted[2,4]+counted[1,4], max(levels),
          [(hex(g),w) for g,w in zip(chain,reports,strict=True)], flush=True)


if __name__ == '__main__':
    local_evidence()
    two_block_control()
