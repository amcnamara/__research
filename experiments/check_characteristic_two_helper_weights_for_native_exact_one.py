"""Literal enumeration of binary helper subcubes and finite-field witness amplitudes."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

import networkx as nx
import z3

from binary_matching_signatures_of_cubic_sat_witnesses import first_mismatch, signed_two_word_prism
from characteristic_two_helper_weights_for_native_exact_one import (
    BAD, SINGLETONS, TernaryCells, binary_blocks, binary_macro, block_table,
    corrected_raw_weights, extension_field_weights, factor, macro_table,
)
from check_matched_ring_probes_for_planar_sat_witnesses import native_words
from check_parsimonious_tubes_for_planar_cubic_sat import assertions, graph_of, sources
from check_sat_loss_at_five_row_junctions import literal_masks, print_native
from parsimonious_tubes_for_planar_cubic_sat import loss
from witness_probe_isolation import BinaryField
from zero_loss_moments_on_the_printed_five_row_source import lift_word


@lru_cache(None)
def printed_profiles(decorated,anchor):
    root,last,blocks = print_native(((1,2,3),),decorated)
    masks = literal_masks(blocks[0])
    n = last-root
    profiles = []
    for raw in range(1 << n):
        fixed = (raw << root) | (anchor << (root-1))
        mask = 0
        for truth in range(8):
            word = fixed | truth
            if all((word & pos) or ((~word) & neg) for pos,neg in masks):
                mask |= 1 << truth
        profiles.append(mask)
    return profiles


def literal_sum(field,decorated,anchor,stages):
    profiles = printed_profiles(decorated,anchor)
    weights = [p for block in stages for p in block]+[(1,0)]
    acc = [0]*8
    support = [[(b,w) for b,w in enumerate(pair) if w] for pair in weights]
    for state in product(*support):
        mask = sum(b << j for j,(b,_) in enumerate(state))
        value = factor(field,*(x for _,x in state))
        for i in range(8):
            if (profiles[mask] >> i) & 1:
                acc[i] ^= value
    return tuple(acc)


def binary_subcubes():
    cnt = Counter()
    f = BinaryField(1)
    for mode,anchor in product((False,True),(0,1)):
        profiles = printed_profiles(mode,anchor)
        n = len(profiles).bit_length()-1
        end = 2*(3+int(mode))
        free = [v for v in range(n) if v not in (end,n-1)]
        values = [profiles[((1-anchor) << end) | sum(((w >> j) & 1) << v for j,v in enumerate(free))]
                  for w in range(1 << len(free))]
        # Independently form the XOR on every coordinate face of the literal private cube.
        for i in range(len(free)):
            stride = 3**i
            nxt = []
            for s in range(0,len(values),2*stride):
                lo,hi = values[s:s+stride],values[s+stride:s+2*stride]
                nxt.extend(lo+hi+[a ^ b for a,b in zip(lo,hi)])
            values = nxt
        assert len(values) == 3**len(free)
        registered = binary_blocks(mode,anchor)
        assert set(values) == set(registered) and len(registered) == 58 and 254 not in registered
        cnt["full binary private subcubes"] += len(values)
        cnt["all private words times literal truths"] += len(profiles)*8
        for mask,stages in registered.items():
            logical = block_table(f,anchor,stages)
            assert logical == literal_sum(f,mode,anchor,stages)
            assert mask == sum(v << i for i,v in enumerate(logical))
            cnt["attaining literal profiles"] += 1
        for k in range(4):
            for chosen in combinations(SINGLETONS,k):
                layout = binary_macro(mode,anchor,chosen)
                assert (layout is not None) == (not mode or k <= 2)
                if layout is not None:
                    verified = [literal_sum(f,mode,anchor,block) for block in layout]
                    values = [factor(f,*(v[w ^ bad] for bad,v in zip(BAD,verified))) for w in range(8)]
                    assert {w for w,v in enumerate(values) if v} == set(chosen)
                    cnt["verified complete five-block supports"] += 1
    return cnt


def extension_fields():
    cnt = Counter()
    rng = Random(6931)
    for degree in range(2,6):
        f = BinaryField(degree)
        for t,mode,anchor in product(range(2,f.size),(False,True),(0,1)):
            stages = extension_field_weights(f,mode,anchor,t)
            profile = literal_sum(f,mode,anchor,stages)
            assert profile == block_table(f,anchor,stages)
            assert not profile[0] and all(profile[1:])
            scale = factor(f,t,t,1 ^ t) if mode else 1
            jumps = [factor(f,t,t),t,1]
            extra = (factor(f,t,t) ^ 1) if mode else t
            for w in range(8):
                predicted = extra if w == 7 else 0
                for j,v in enumerate(jumps):
                    if (w >> j) & 1:
                        predicted ^= v
                assert profile[w] == f.multiply(scale,predicted)
            table = macro_table(f,anchor,(stages,)*5)
            assert {w for w,v in enumerate(table) if v} == set(SINGLETONS)
            cnt["extension-field printed guard profiles"] += 1
            for rows in (signed_two_word_prism(),sources()[0],sources()[2]):
                old = tuple((rng.randrange(f.size),rng.randrange(f.size)) for _ in rows)
                weights = corrected_raw_weights(f,rows,table,old)
                score = direct = 0
                for bits in product((0,1),repeat=len(old)):
                    expected = 0 if loss(rows,bits) else factor(f,*(p[b] for p,b in zip(old,bits)))
                    value = factor(f,*(p[b] for p,b in zip(weights,bits)))
                    for row in rows:
                        w = sum((bits[abs(v)-1] ^ (v < 0)) << j for j,v in enumerate(row))
                        for bad in BAD:
                            value = f.multiply(value,profile[w ^ bad])
                    assert expected == value
                    score ^= value
                    direct ^= expected
                    cnt["contracted literal block applications"] += len(rows)*len(BAD)
                assert score == direct
    return cnt


def trit_cells():
    cnt = Counter()
    for host in sources()[:2]:
        family = TernaryCells(host)
        graph = graph_of(family.rows)
        assert nx.is_connected(graph) and nx.check_planarity(graph)[0] and all(d == 3 for _,d in graph.degree())
        k = len(host)
        actual = {}
        for choices in product(range(3),repeat=k):
            word = family.word(choices)
            assert not loss(family.rows,word)
            phases = tuple(next(i for i,v in enumerate(family.rows[j]) if word[v-1])
                           for j in family.selectors)
            assert phases not in actual
            actual[phases] = word
        assert len(actual) == 3**k
        xs = [z3.Bool(f'b{i}') for i in range(len(family.rows))]
        solver = z3.Solver()
        solver.add(*assertions(family.rows,xs))
        residual = set(actual.values())
        while solver.check() == z3.sat:
            model = solver.model()
            word = tuple(int(z3.is_true(model.eval(x,model_completion=True))) for x in xs)
            residual.remove(word)
            solver.add(z3.Or(*(x != bool(b) for x,b in zip(xs,word))))
        assert not residual
        cnt["complete independently enumerated trit words"] += len(actual)
        for omitted in product(range(3),repeat=k):
            assert sum(all(a != b for a,b in zip(phases,omitted)) for phases in actual) == 2**k
            cnt["fixed-anchor capacity tests"] += 1
        chosen = [x for phase,x in actual.items() if all(t != 0 for t in phase)]
        for anchor in (0,1):
            layouts = []
            for row in family.rows:
                needed = frozenset(sum(bits[v-1] << j for j,v in enumerate(row)) for bits in chosen)
                assert len(needed) <= 2
                layout = binary_macro(True,anchor,needed)
                layouts.append(macro_table(BinaryField(1),anchor,layout))
            passed = [bits for bits in actual.values() if all(tbl[sum(bits[v-1] << j for j,v in enumerate(row))]
                                                               for row,tbl in zip(family.rows,layouts))]
            assert set(passed) == set(chosen)
            cnt["attained binary affine chart words"] += len(passed)
        for phase in (tuple([0]*k),tuple([1]*k),tuple([2]*k)):
            cnt["complete numbered native rows"] += native_words(family.rows,actual[phase])
            cnt["complete bare and decorated words"] += 4
    return cnt


def full_pinned_minors():
    cnt = Counter()
    for rows in (signed_two_word_prism(),sources()[1],sources()[2]):
        word = next(x for x in product((0,1),repeat=len(rows)) if not loss(rows,x))
        old = sum(b << i for i,b in enumerate(word))
        cnf = [tuple(-v if bad & (1 << j) else v for j,v in enumerate(row))
               for row in rows for bad in BAD]
        for target_clause,row in enumerate(rows):
            truth = sum((word[abs(v)-1] ^ (v < 0)) << j for j,v in enumerate(row))
            selected = 5*target_clause+BAD.index(7 ^ truth)
            for mode,anchor in product((False,True),(0,1)):
                start,last,blocks = print_native(cnf,mode)
                masks = [m for block in blocks for m in literal_masks(block)]
                width = 3+int(mode)
                base = start+1+selected*(3*width+1)
                controls = {}
                for j in range(3):
                    first = base+j*width
                    controls[first+1] = int(mode or j != 1)
                    controls[first+2] = 1
                controls[base+2*width] = 1-anchor
                controls[base+3*width] = 0
                if mode:
                    controls[base+3] = 1-anchor
                    controls[base+2*width+3] = anchor
                kept = (base,base+width,base+width+3 if mode else base+1)
                pinned = lift_word(cnf,old,mode,anchor,False)
                for v,b in controls.items():
                    pinned = (pinned & ~(1 << (v-1))) | (b << (v-1))
                minor = []
                for w in range(8):
                    actual = pinned
                    for j,v in enumerate(kept):
                        actual = (actual & ~(1 << (v-1))) | (((w >> j) & 1) << (v-1))
                    assert actual.bit_length() <= last
                    value = int(all(actual & pos or (~actual) & neg for pos,neg in masks))
                    x,y,t = ((w >> j) & 1 for j in range(3))
                    expected = len({x,y,t}) > 1 if mode else x == y and (x == anchor or t == 1)
                    assert value == expected
                    minor.append(value)
                    cnt["numbered rows in full physical pin minors"] += len(masks)
                assert sum(minor[i]*minor[7 ^ i] for i in range(4))%2 == 1
                assert first_mismatch(BinaryField(1),minor) is not None
                cnt["actual three-terminal obstructions"] += 1
    for mode,truth in product((False,True),range(1,8)):
        jump = (truth & -truth).bit_length()-1
        width = 3+int(mode)
        root,last,blocks = print_native(((1,2,3),),mode)
        masks = literal_masks(blocks[0])
        good = []
        for private in range(1 << (last-root)):
            def b(j,k):
                return (private >> (width*j+k)) & 1
            if (any(b(j,1) != (j == jump) or not b(j,2) for j in range(3))
                    or (private >> (last-root-1)) or (mode and b(jump,3))):
                continue
            for anchor in (0,1):
                word = truth | (anchor << (root-1)) | (private << root)
                if all(word & pos or (~word) & neg for pos,neg in masks):
                    good.append(word)
        assert len(good) == 2 and (good[0] ^ good[1]).bit_count() >= 4
        cnt["ordinary clauses with two isolated anchor words"] += 1
    return cnt


if __name__ == "__main__":
    for check in (binary_subcubes,extension_fields,trit_cells,full_pinned_minors):
        print(check.__name__,dict(check()),flush=True)
