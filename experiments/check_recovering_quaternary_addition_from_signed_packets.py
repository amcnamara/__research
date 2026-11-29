"""Exhaust signed addition charts, inconsistent cycles, affine covers and named completions."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
from unittest.mock import patch

from balanced_native_witnesses_from_seven_windows import balanced_source, extend_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from check_xor_output_parity_path import small
from completing_balanced_physical_witnesses import GrowingParityStage, UniformMaximumCorrection
from learning_quaternary_witness_codes import QuaternaryGroup
from physical_bias_on_sparse_matching_chains import prepare_physical_draw
from recovering_quaternary_addition_from_signed_packets import (
    DIGITS, PERMUTATIONS, ModFourFiber, SignedAdditionNetwork,
    addition_catalog, opposite, signed_packet,
)
from sampler_local_views import mgg_edges


IDENTITY = DIGITS
CROSS = (0,2,1,3)


def transform(frame, sign=1, offset=0):
    return tuple((sign*x+offset)%4 for x in frame)


def encoded(n, specifications, rng, shuffle=True):
    registers = tuple((2*v+1,2*v+2) for v in range(n))
    last = 2*n
    packets = []
    for ports,frames in specifications:
        packet,last = signed_packet(registers,ports,frames,last)
        packets.append(packet)
    if shuffle:
        names = list(range(1,last+1))
        rng.shuffle(names)
        neg = {j for j in range(2*n+1,last+1) if rng.randrange(2)}
        changed = []
        for ports,rows in packets:
            clauses = []
            for row in rows:
                literals = [names[abs(x)-1]*(-1 if (x < 0) ^ (abs(x) in neg) else 1) for x in row]
                rng.shuffle(literals)
                clauses.append(tuple(literals))
            rng.shuffle(clauses)
            changed.append((ports,clauses))
        rng.shuffle(changed)
        packets = changed
        registers = tuple(tuple(names[j-1] for j in pair) for pair in registers)
    return registers,packets,last


def digits(word,registers):
    return tuple(sum((word >> (j-1) & 1) << i for i,j in enumerate(pair)) for pair in registers)


def direct_outputs(specs,raw):
    return all((a[raw[i]]+b[raw[j]])%4 == c[raw[k]] for (i,j,k),(a,b,c) in specs)


def local_tables(rng):
    catalog = addition_catalog()
    counts = Counter()
    for a,b,c in product(PERMUTATIONS,repeat=3):
        values = tuple(c.index((x+y)%4) for x in a for y in b)
        assert tuple(map(opposite,catalog[values])) == tuple(map(opposite,(a,b,c)))
        counts[values] += 1
    assert len(counts) == 432 and set(counts.values()) == {32}
    base = tuple((x+y)%4 for x,y in product(DIGITS,repeat=2))
    agreements = Counter()
    scores = 0
    for table,frames in catalog.items():
        specs = [((0,1,2),(IDENTITY,)*3),((0,1,2),frames)]
        registers,packets,last = encoded(3,specs,rng)
        net = SignedAdditionNetwork(registers,packets,names=last)
        expected = {r for r in product(DIGITS,repeat=3) if direct_outputs(specs,r)}
        assert len(expected) == sum(y == z for y,z in zip(base,table))
        agreements[len(expected)] += 1
        points = [net.unrank(i) for i in range(net.count)]
        assert len(points) == len(expected) and {digits(w,registers) for w in points} == expected
        masks = literal_masks(row for _,rows in packets for row in rows)
        assert all(not loss(masks,w) for w in points)
        scores += len(points)*len(masks)
    assert agreements == {0:21,1:32,2:48,3:64,4:168,6:48,8:18,9:32,16:1}
    return sum(counts.values()),len(counts),dict(sorted(agreements.items())),scores


def modular_systems(rng):
    choices = 0
    for n in range(6):
        for j in range(90):
            eqs = [({v:rng.randrange(4) for v in range(n)},rng.randrange(4))
                   for _ in range(rng.randrange(7))]
            if j % 3 == 0:
                target = rng.choices(DIGITS,k=n)
                eqs = [(t,sum(a*target[v] for v,a in t.items())%4) for t,_ in eqs]
            f = ModFourFiber(n,eqs)
            actual = {w for w in product(DIGITS,repeat=n)
                      if all(sum(a*w[v] for v,a in t.items())%4 == b for t,b in eqs)}
            assert f.count == len(actual) and {f.unrank(i) for i in range(f.count)} == actual
            choices += 4**n
    return choices


def cycle_cases(rng):
    checked = scored = 0
    for n in (3,4,9):
        frames = rng.choices(PERMUTATIONS,k=3*n)
        for negate,shift in product((False,True),DIGITS):
            specs = []
            for i in range(n):
                f = frames[i]
                j = (i+1)%n
                h = transform(frames[j],-1 if negate and j == 0 else 1,shift if j == 0 else 0)
                for v,g in ((i,f),(j,h)):
                    specs.append(((v,n+2*i,n+2*i+1),(g,frames[n+2*i],frames[n+2*i+1])))
            regs,packets,last = encoded(3*n,specs,rng)
            good = [d for d in DIGITS if d == ((-d if negate else d)+shift)%4]
            for pin in (None,*DIGITS):
                pins = {} if pin is None else {0:pin}
                net = SignedAdditionNetwork(regs,packets,names=last+1,pins=pins)
                possibilities = good if pin is None else [d for d in good if d == frames[0][pin]]
                assert net.count == 2*len(possibilities)*4**n and not net.conflicts
                if net.count:
                    masks = literal_masks(r for _,rows in packets for r in rows)
                    for _ in range(3):
                        word = net.draw(rng)
                        ds = digits(word,regs)
                        assert direct_outputs(specs,ds) and not loss(masks,word)
                        assert pin is None or ds[0] == pin
                        scored += len(masks)
                checked += 1
    return checked,scored


def coset_projections(raw_frame):
    """Every contained coset of a named Latin triple, in all 27 coordinate chart types."""
    charts = [next(f for f in PERMUTATIONS if opposite(f) == s) for s in (1,2,3)]
    group = QuaternaryGroup(3)
    add = [[group.multiply(x,y) for y in range(64)] for x in range(64)]
    proj = {}
    found = 0
    for chart in product(range(3),repeat=3):
        cx,cy,cz = (charts[i] for i in chart)
        points = {group.pack((cx[x],cy[y],cz[(raw_frame[x]+y)%4])) for x,y in product(DIGITS,repeat=2)}
        fibers = Counter()
        for origin in points:
            ambient = {add[group.inverse(origin)][x] for x in points}
            tiny = frozenset({0})
            todo = [tiny]
            visited = {tiny}
            while todo:
                h = todo.pop()
                outputs = frozenset(cx.index(group.unpack(add[origin][x])[0]) for x in h)
                fibers[outputs] = max(fibers[outputs],len(h)//len(outputs))
                for g in ambient-h:
                    cosets = (g,add[g][g],group.inverse(g))
                    big = h.union(add[u][x] for u in cosets for x in h)
                    if big <= ambient and big not in visited:
                        visited.add(big)
                        todo.append(big)
            found += len(visited)
        proj[chart] = fibers
    return proj,found


def sharp_charts():
    first,a = coset_projections(IDENTITY)
    second,b = coset_projections(CROSS)
    sizes = Counter()
    for u,v,w,s,t in product(range(3),repeat=5):
        left,right = first[u,v,w],second[u,s,t]
        sizes[max(len(x)*l*right[x] for x,l in left.items())] += 1
    assert max(sizes) == 16 and sum(sizes.values()) == 243
    return a+b,dict(sorted(sizes.items()))


def crossing_cells(rng):
    costs = []
    for n in (1,2,3,4):
        specs = []
        for i in range(n):
            x,a,b,c,d = range(5*i,5*i+5)
            specs.extend((((x,a,b),(IDENTITY,)*3),((x,c,d),(CROSS,IDENTITY,IDENTITY))))
        for i in range(n-1):
            specs.append(((5*i+1,5*i+6,5*n+i),(IDENTITY,)*3))
        regs,packets,last = encoded(6*n-1,specs,rng)
        net = SignedAdditionNetwork(regs,packets,names=last)
        assert net.count == 64**n and net.projection_size == len(net.fibers) == 4**n
        assert all(f.count == 16**n for _,f in net.fibers)
        masks = literal_masks(r for _,rows in packets for r in rows)
        for j in range(100):
            word = net.draw(rng)
            assert not loss(masks,word) and direct_outputs(specs,digits(word,regs))
        costs.append((n,net.projection_size,net.count))
    return costs


def expanding_controls(rng):
    results = []
    for side in (4,8):
        n = side**2
        edges = sorted(set(tuple(sorted(e)) for e in mgg_edges(side)))
        e = len(edges)
        frames = rng.choices(PERMUTATIONS,k=n+4*e)
        simple = []
        for j,(u,v) in enumerate(edges):
            transforms = [transform(frames[w],rng.choice((1,3)),rng.randrange(4)) for w in (u,v,n+j)]
            simple.append(((u,v,n+j),transforms))
        narrow = []
        for j,(u,v) in enumerate(edges):
            a,b,c,d = range(n+4*j,n+4*j+4)
            for x in (u,v):
                narrow.append(((x,a,b),(frames[x],frames[a],frames[b])))
                crossed = tuple(CROSS[z] for z in frames[x])
                narrow.append(((x,c,d),(crossed,frames[c],frames[d])))
        for specs,count,variables,branches in ((simple,4**n,n+e,1),(narrow,4**(1+2*e),n+4*e,4)):
            regs,packets,last = encoded(variables,specs,rng)
            net = SignedAdditionNetwork(regs,packets,names=last)
            assert net.count == count and net.projection_size == len(net.fibers) == branches
            assert len(net.conflicts) == (0 if branches == 1 else n)
            masks = literal_masks(row for _,rows in packets for row in rows)
            for _ in range(4):
                word = net.draw(rng)
                assert direct_outputs(specs,digits(word,regs)) and not loss(masks,word)
            results.append((side,len(specs),last,len(masks),len(net.conflicts),branches,count.bit_length()-1))
    return results


def physical_checks(rng):
    specs = [((0,1,2),(IDENTITY,)*3)]
    regs,packets,last = encoded(3,specs,rng)
    net = SignedAdditionNetwork(regs,packets,names=last)
    rows = list(packets[0][1])
    registers,expanded = balanced_source(last,rows)
    masks = literal_masks(expanded)
    for i in range(net.count):
        word = net.unrank(i)
        for pad in (0,1):
            assert loss(masks,extend_word(last+2,word,pad)) == 0
            assert loss(masks,extend_word(last+2,word ^ (1 << (regs[2][0]-1)),pad)) > 0
    with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
               side_effect=lambda n,source,order,draw,**kw:(n,source,order,draw)) as entry:
        for pins in ({},{1:3}):
            supplied = SignedAdditionNetwork(regs,packets,names=last,pins=pins)
            n,source,order,draw = supplied.physical_sampler(2)
            assert n == last and order == 2 and len(source) == len(rows)+2*len(pins)
            for _ in range(8):
                w = draw(rng)
                assert not loss(literal_masks(source),w)
                assert all(digits(w,regs)[v] == d for v,d in pins.items())
        assert entry.call_count == 2
    # Use a single extracted uniform digit bit as the two valid orientations of
    # the literal joint corrected path. Both real per-orientation stages enter its race.
    body,native_rows = small(2,{})
    @lru_cache(maxsize=2)
    def fixed(label):
        return GrowingParityStage(body.stage,{(0,1):label[0]},copies=2)
    masses = [fixed(bytes((i,))).exact_count() for i in (0,1)]
    assert max(masses) < 2*min(masses)
    def maximum(gen):
        return bytes(((net.draw(gen) >> (regs[0][0]-1)) & 1,))
    law = UniformMaximumCorrection(1,maximum,lambda x: True,8)
    physical = prepare_physical_draw(law,fixed,body)
    seen = set()
    for _ in range(18):
        word,colors = physical(rng)
        assert set(word) == {abs(v) for row in native_rows for v in row}
        assert len(colors) == (body.stage.base.spacer+1)*len(native_rows) and set(colors) <= {0,1,2}
        seen.add(word[4]^word[9])
    assert seen == {0,1}
    return 4*net.count*len(masks),48*comb(registers+2,3),18


def invalid_controls():
    registers = tuple((2*i+1,2*i+2) for i in range(3))
    (ports,rows),last = signed_packet(registers,(0,1,2),(IDENTITY,)*3,6)
    # Two fresh bits in one extra proper row give multiple completions.
    bad = [((ports,rows+((1,last+1,last+2),)),),((ports,rows),(ports,rows))]
    errors = 0
    for packets in bad:
        try:
            SignedAdditionNetwork(registers,packets)
        except ValueError:
            errors += 1
    assert errors == len(bad)
    # A table for the Klein four addition obstructs cyclic recognition.
    assert tuple(x^y for x,y in product(DIGITS,repeat=2)) not in addition_catalog()
    return errors


if __name__ == "__main__":
    rng = Random(310720)
    print("presentations, distinct tables, overlap sizes, literal scores",local_tables(rng))
    print("assignments in modular systems",modular_systems(rng),"rejected malformed prints",invalid_controls())
    print("pinned cycle counts and shuffled row scores",cycle_cases(rng))
    print("rooted local cosets and largest two-packet chart sizes",sharp_charts())
    print("independent conflicts, branches and witness counts",crossing_cells(rng))
    print("side, packets, bits, rows, conflicts, branches, log2 witnesses",expanding_controls(rng))
    print("balanced row scores, registered program rows, full miniature draws",physical_checks(rng))
