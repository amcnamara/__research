"""Exact word loss and round trips after hiding the entire physical numbering."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb
from random import Random

from check_recover_old_clauses_from_robust_reprints import canonical, old_formula, print_rows
from check_sat_loss_at_five_row_junctions import print_native
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from word_maps_for_anonymous_robust_reprints import AnonymousRawMaps, AnonymousWordMaps


def alternate_links(side):
    return [(i,j,14-c) for i,j,c in colored_links(side)]


def old_words(names):
    sites = sorted(names)
    return (dict(zip(sites,bits)) for bits in product((0,1),repeat=len(sites)))


def raw_controls():
    corners = [tuple(v*(-1 if b else 1) for v,b in zip((1,2,3),bits))
               for bits in product((0,1),repeat=3)]
    fixtures = [[c] for c in corners]+[[(1,-2,3),(1,-2,3),(-3,4,-2)],corners,
                                       old_formula(True),old_formula(False)]
    counts = Counter()
    for j,old in enumerate(fixtures):
        rng = Random(50023+j)
        lift = RobustMatchingLift(old,13,reference_links=alternate_links if j%2 else colored_links)
        names = list(range(1,2*lift.fibers+1))
        rng.shuffle(names)
        signs = [rng.getrandbits(1) for _ in names]
        charges = {}
        for sites,bit in raw_parity_rows(lift):
            a,b,c = (u-1 for u in sites)
            key = tuple(sorted((names[a],names[b],names[c])))
            charges[key] = bit^signs[a]^signs[b]^signs[c]
        maps = AnonymousRawMaps(set(charges),charges,76*len(charges),19)
        assert canonical(maps.source.clauses)==canonical(old)
        found = {frozenset(tuple(sorted(p)) for p in hub) for hubs in maps.hubs.values() for hub in hubs}
        actual = {frozenset(tuple(sorted((names[2*f],names[2*f+1]))) for shore in lift.modules[h] for f in shore)
                  for hubs in lift.hubs.values() for h in hubs}
        assert found == actual
        counts['signed raw triples'] += len(charges)
        counts['registered twin memberships'] += 39*len(actual)
        for u in old_words(maps.input_names):
            raw = maps.encode(u)
            assert maps.raw_loss(raw) == 4*len(lift.gates)+2*maps.old_loss(u)
            assert maps.round(raw) == u
            counts['attaining old words'] += 1
            # Make all hubs in one old wire mixed, using distinct pure hub sites.
            v = sorted(u)[counts['attaining old words']%len(u)]
            for hub in maps.hubs[v]:
                a = next(p[0] for p in hub if len(maps.geometry.clean_neighbors[p[0]])==48)
                raw[a] ^= 1
            candidates = maps.round_candidates(raw)
            counts['different losses at a tie'] += maps.old_loss(candidates[0]) != maps.old_loss(candidates[1])
            assert 2*maps.old_loss(maps.round(raw)) <= maps.raw_loss(raw)-4*len(lift.gates)
            counts['damaged words'] += 1
        for _ in range(3):
            raw = {v:rng.getrandbits(1) for v in maps.base}
            assert 2*maps.old_loss(maps.round(raw)) <= maps.raw_loss(raw)-4*len(lift.gates)
            counts['damaged words'] += 1
    assert counts['different losses at a tie'] > 0
    return dict(counts)


def private_switches():
    checked = 0
    for decorated in (False,True):
        _,_,(rows,) = print_native(((1,2,3),),decorated)
        row = next(tuple(x for x in c) for c in rows if all(abs(x)>4 for x in c))
        assert len({abs(x) for x in row}) == 3
        for word in product((0,1),repeat=3):
            histogram = Counter(sum(not any(b^((x<0)^s) for b,x,s in zip(word,row,signs[3*i:3*i+3]))
                                    for i in range(3)) for signs in product((0,1),repeat=9))
            assert histogram == {j:comb(3,j)*7**(3-j) for j in range(4)}
            checked += sum(histogram.values())
    return checked


def private_excess():
    checked = 0
    for decorated in (False, True):
        _, _, (rows,) = print_native(((1, 2, 3),), decorated)
        private = [row for row in rows if min(map(abs, row)) > 4]
        a, b = next((a, b) for a in private for b in private
                    if len(set(map(abs, a)) | set(map(abs, b))) == 5 and set(a) & set(b))
        sites = sorted(set(map(abs, a)) | set(map(abs, b)))
        for word in product((0, 1), repeat=5):
            simultaneous = 0
            for switches in product((0, 1), repeat=5):
                signed_word = dict(zip(sites, (v ^ s for v, s in zip(word, switches))))
                simultaneous += not any(signed_word[abs(x)] ^ (x < 0) for x in a + b)
                checked += 1
            assert simultaneous == 1
    return checked


def literal_suite(old,decorated,seed,sparse=False):
    lift = RobustMatchingLift(old,13,reference_links=alternate_links)
    physical_rows = lambda: print_rows(reprinted_clauses(lift),2*lift.fibers,decorated,seed)
    def emitted():
        for row in physical_rows():
            if sparse:
                yield tuple((1 if x>0 else -1)*((1<<70)+abs(x)*7) for x in row)
            else:
                yield row
    maps = AnonymousWordMaps(emitted())
    assert canonical(maps.source.clauses)==canonical(old)
    old_min = min(maps.raw.old_loss(u) for u in old_words(maps.raw.input_names))
    old_max = max(maps.raw.old_loss(u) for u in old_words(maps.raw.input_names))
    chosen = [next(u for u in old_words(maps.raw.input_names) if maps.raw.old_loss(u)==v)
              for v in (old_min,old_max)]
    counts = Counter()
    for i,u in enumerate(chosen):
        for anchor in (0,1):
            physical = maps.encode(u,anchor)
            assert physical[maps.blocks.name(maps.blocks.anchor)]==anchor
            assert len(physical)==len(maps.blocks.present) and maps.round(physical)==u
            actual = maps.blocks.loss(physical)
            assert actual==4*len(lift.gates)+2*maps.raw.old_loss(u)
            counts['full attaining words'] += 1
            # Independently score the received literals, including private/anchor complements.
            if i==anchor==0:
                assert sum(not any(physical[abs(x)]^(x<0) for x in c) for c in emitted()) == actual
                counts['independently re-emitted rows'] += maps.blocks.printed_rows
            for v in list(maps.raw.base)[:31]:
                physical[maps.blocks.name(v)] ^= 1
            for sites in list(maps.blocks.private.values())[:37]:
                physical[maps.blocks.name(sites[-1])] ^= 1
            raw = {v:physical[maps.blocks.name(v)] for v in maps.raw.base}
            dirty = maps.blocks.loss(physical)
            assert 4*len(lift.gates)+2*maps.raw.old_loss(maps.round(physical)) <= maps.raw.raw_loss(raw) <= dirty
            counts['full damaged words'] += 1
            del physical
    return maps.source.printed_rows, (old_min,old_max), dict(counts)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--full-no',action='store_true',help='also emit the proper eight-corner NO instance')
    parser.add_argument('--literal-only',action='store_true',help='skip the raw and private-sign controls')
    args = parser.parse_args()
    if not args.literal_only:
        print('Raw name, switch and routing controls',raw_controls(),flush=True)
        print('Disjoint private-row sign switches',private_switches(),flush=True)
        print('Private two-row excess under a hidden signing', private_excess(), flush=True)
    print('Complete bare print',literal_suite([(-1,-2,-3)],False,503),flush=True)
    print('Complete decorated print with 71-bit site names',literal_suite([(1,-2,3)],True,809,True),flush=True)
    if args.full_no:
        corners = [tuple((-v if b else v) for v,b in zip((1,2,3),bits))
                   for bits in product((0,1),repeat=3)]
        print('Complete eight-corner NO print',literal_suite(corners,False,643),flush=True)
