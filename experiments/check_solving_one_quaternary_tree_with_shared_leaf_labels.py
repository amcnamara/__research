"""Exact atom sets, decoded formula counts and large native cut-width controls."""

from collections import Counter
from itertools import permutations, product
from random import Random
from unittest.mock import patch

from boolean_formulas_in_one_quaternary_tree import QuaternaryFormulaTree, SWAP, balanced, clause_formula
from boolean_search_in_quaternary_additions import Packet, named_packet_word
from check_boolean_formulas_in_one_quaternary_tree import agrees, score
from check_sampling_quaternary_additions_with_repeated_registers import frame_source, joined_copies
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestLaw, SharedLabelTreeLaw, tree_boundaries


def small_atoms(seed):
    rng = Random(seed)
    regs = tuple((2*i+1,2*i+2) for i in range(12))
    external = [0,1,2]*4
    scopes = [(0,1,3)] + [(j+1,external[j],j+2) for j in range(2,10)] + [(11,1,2)]
    last = 2*len(regs)
    packets = []
    for v,sites in enumerate(scopes):
        frames = []
        for j,e in enumerate(sites):
            if e < 3:
                frames.append(rng.choice(tuple(permutations(DIGITS))))
            else:
                p = SWAP if j == 0 and (v+seed)%4 == 0 else DIGITS
                sign,shift = rng.choice((-1,1)),rng.randrange(4)
                frames.append(tuple((sign*x+shift)%4 for x in p))
        first = last+1
        (_,rows),last = signed_packet(regs,sites,frames,last)
        packets.append(Packet(sites,frames,rows,first))
    rows = [tuple(rng.sample(row,3)) for p in packets for row in p.rows]
    rng.shuffle(rows)
    words = set()
    for external in product(DIGITS,repeat=3):
        digits = list(external)+[0]*9
        for packet in packets:
            a,b,c = packet.ports
            f,g,h = packet.frames
            predicted = h.index((f[digits[a]]+g[digits[b]])%4)
            if packet is packets[-1] and digits[c] != predicted:
                break
            digits[c] = predicted
        else:
            word = 0
            for packet in packets:
                word |= named_packet_word(regs,packet,digits)
            for pad in range(4):
                words.add(word | (pad << last))
    for law_type in (SharedLabelTreeLaw, AlignedForestLaw):
        law = law_type(rows,names=last+2)
        assert {law.unrank(j) for j in range(law.count)} == words
        assert all(not score(rows,w,last+2) for w in words)
        assert law.witness(excluded=words) is None
        if words:
            sample = law.draw(rng)
            assert law.witness(excluded=words-{sample}) == sample
    return len(words)


def balanced_counts():
    rng = Random(2478)
    stats = []
    for clauses,reference in (([(1,2,-3)],False), ([(1,1,1),(-1,-1,-1)],False),
                              ([(1,1,1)],True), ([(1,1,1),(-1,-1,-1)],True)):
        names,formula = clause_formula(clauses,reference=reference)
        tree = QuaternaryFormulaTree(names,formula)
        rows = [tuple(rng.sample(row,3)) for row in tree.rows]
        rng.shuffle(rows)
        law = SharedLabelTreeLaw(rows)
        scale = 1 << (len(names)+2*len(tree.dummies))
        true = sum(agrees(clauses,names,b,reference) for b in range(1<<len(names)))
        assert law.count == scale*true and law.width <= max(len(names),3)
        assert law.bag_width <= max(3,3*law.width//2)
        switches = set()
        if true:
            for _ in range(16):
                w = law.draw(rng)
                assert not score(rows,w,tree.names)
                bits = tree.read(w)
                assert agrees(clauses,names,bits,reference)
                switches.add(bits>>(len(names)-1))
            if reference:
                assert switches == ({0,1} if true > 1 else {0})
        else:
            assert law.witness() is None
        stats.append((law.count//scale, law.width, law.bag_width))
    return stats


def mixed_external_print(source):
    """Read every original register in the opposite order in its second projector."""
    original = {w.register for w in source.inputs.values()}
    seen = Counter()
    rows = []
    last = 2*len(source.registers)
    for packet in source.packets:
        frames = []
        for e,frame in zip(packet.ports,packet.frames):
            if e in original:
                if seen[e]//4 == 1:
                    frame = tuple(frame[SWAP[x]] for x in DIGITS)
                seen[e] += 1
            frames.append(frame)
        local = tuple(source.registers[e] for e in packet.ports)
        (_,group),last = signed_packet(local,(0,1,2),frames,last)
        rows.extend(group)
    assert all(k in (8,12) for k in seen.values())
    return tuple(rows)


def large():
    rng = Random(233)
    controls = []
    for size in (4,16,64):
        names = list(range(1,size+1))
        tree = QuaternaryFormulaTree(names,balanced("parity",names))
        law = SharedLabelTreeLaw(tree.rows)
        assert law.count == 4**(3*size+6)//2 and law.width == law.bag_width == 3
        w = law.draw(rng)
        assert not score(tree.rows,w,tree.names) and tree.read(w).bit_count()%2 == 1
        # Repeat all inputs across one cut, changing the raw order on the second occurrence.
        expr = ("parity",balanced("parity",names),balanced("parity",[*names,1]))
        wide = QuaternaryFormulaTree(names,expr)
        rows = mixed_external_print(wide)
        forest = AlignedForestLaw(rows)
        width = max(map(len,tree_boundaries(forest)[-1].values()))
        assert width == size and len(forest.roots) == 1
        assert forest.count == 4**(size+len(wide.dummies))//2
        for rank in (0,forest.count-1,rng.randrange(forest.count)):
            w = forest.unrank(rank)
            assert not score(rows,w,wide.names)
            bits = [(w>>(2*i))&3 for i in range(size)]
            assert (sum((d>>1) for d in bits)+sum(d&1 for d in bits[1:]))%2 == 1
        with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                   side_effect=lambda n,formula,order,draw,**kw: (n,formula,order,draw)) as entry:
            n,formula,order,draw = forest.physical_sampler(2)
            assert (n,formula,order) == (wide.names,rows,2) and not score(rows,draw(rng),n)
            entry.assert_called_once()
        controls.append((size,len(tree.rows),len(rows),width,forest.count.bit_length()))
    return controls


def general_forests():
    rng = Random(293)
    cyclic,_,_ = joined_copies(1,1,rng)
    fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    disconnected = frame_source([(0,1,2),(0,3,4),(0,5,6),(7,8,9)])
    reports = []
    for rows,expected in ((cyclic,64),(frame_source(fano),32),(frame_source(fano,bad=True),0),
                          (disconnected,4**6)):
        law = AlignedForestLaw(rows)
        assert law.count == expected
        for i in range(min(6,expected)):
            assert not score(rows,law.unrank(i),law.names)
        reports.append((len(law.roots),expected))
    return reports


if __name__ == "__main__":
    print("complete literal padded atom sets", [small_atoms(i) for i in range(8)],flush=True)
    print("Boolean multiplicities divided by the predicted factors and actual widths",balanced_counts(),flush=True)
    print("growing three-label cuts and one-root mixed wide cuts",large(),flush=True)
    print("cyclic, Fano, empty and disconnected aligned-forest counts",general_forests(),flush=True)
