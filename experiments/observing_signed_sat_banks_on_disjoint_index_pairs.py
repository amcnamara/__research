"""Acquire a signed law on a reference triangle and its spokes from disjoint observed index slots."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice

from identifying_left_queries_from_opposite_folded_banks import atom
from merging_differently_trimmed_queries_on_twin_sat_sites import group_child_means


@dataclass
class IndexedViews:
    laws: dict
    extended: dict
    panels: int
    child_means: int
    pure_parents: int


def index_panels(colors, anchor_size):
    colors = sorted(colors)
    reserved = 8*anchor_size
    if anchor_size < 1 or len(colors) < max(3,reserved+3):
        raise ValueError("too few indices for the absolute reference pair and the anchors")
    a,b,c = colors[:3]
    width = len(colors)-reserved-2
    for offset in range(2,len(colors),width):
        group = colors[offset:offset+width]
        available = [v for v in colors[2:] if v not in group][:reserved]
        slots = tuple(zip(available[::2],available[1::2],strict=True))
        fresh = [(a,b),*((a,t) for t in group)]
        if c in group:
            fresh.append((b,c))
        yield (slots[:2*anchor_size],slots[2*anchor_size:]),tuple(fresh)


def observe_stars(weights, index):
    stars = []
    for star,mass in weights.items():
        if mass <= 0 or len(star) != 2 or len(star[0]) != len(star[1]):
            raise ValueError("expected positive equal-size indexed banks")
        arms = []
        used = set()
        for bank in star:
            arm = {}
            for a,b in bank:
                indices = tuple(sorted((index[abs(a)],index[abs(b)])))
                if indices[0] == indices[1] or used.intersection(indices):
                    raise ValueError("an injection index repeats in one measured star")
                used.update(indices)
                arm[indices] = atom(a,b)
            arms.append(arm)
        stars.extend(((arms[0],arms[1],mass),(arms[1],arms[0],mass)))
    if not stars:
        raise ValueError("empty indexed inventory")
    return stars


def frozen_means(counts):
    def freeze(arm):
        total = sum(arm.values())
        if not total:
            raise ValueError("a conditioned fresh index pair is absent from one bank")
        return tuple(sorted((token,Fraction(q,total)) for token,q in arm.items()))
    return tuple(map(freeze,counts))


def one_panel(stars, slots, fresh):
    anchor_size = len(slots[0])//2
    reference = fresh[0]
    events = {}
    for left,right,mass in stars:
        arms = left,right
        if any(any(pair not in arm for pair in selected) for arm,selected in zip(arms,slots,strict=True)):
            continue
        evidence = tuple(tuple(arm[p] for p in selected) for arm,selected in zip(arms,slots,strict=True))
        outcomes = events.setdefault(evidence,{})
        for pair in fresh:
            for side,arm in enumerate(arms):
                if pair in arm:
                    outcomes.setdefault(pair,(Counter(),Counter()))[side][arm[pair]] += mass
    extensions = defaultdict(set)
    means = {}
    for evidence,outcomes in events.items():
        if set(outcomes) != set(fresh):
            raise ValueError("a registered fresh index pair lacks observations")
        local = {p:frozen_means(arms) for p,arms in outcomes.items()}
        key = local[reference]
        if means.setdefault(key,local) != local:
            raise ValueError("equal reference laws give different target-pair laws")
        parent = tuple(arm[:anchor_size] for arm in evidence)
        extensions[parent].add(key)
    if not means:
        raise ValueError("no complete observed anchor")
    return extensions,means


def indexed_bank_views(weights,index,anchor_size,threshold,*,reference_only=False):
    stars = observe_stars(weights,index)
    colors = sorted(set(index.values()))
    panels_to_read = index_panels(colors,anchor_size)
    reference_pairs = set()
    if len(colors) >= 3:
        a,b,c = colors[:3]
        reference_pairs = {(a,b)} if reference_only else {(a,b),(a,c),(b,c)}
    if reference_only:
        panels_to_read = islice(panels_to_read,1)
    all_means = {}
    expected_extensions = None
    panels = 0
    for slots,fresh in panels_to_read:
        if reference_only:
            fresh = fresh[:1]
        extensions,means = one_panel(stars,slots,fresh)
        # The parent keys use unrelated raw slots in different panels. Their sets
        # of possible reference distributions are literally comparable.
        signatures = {frozenset(children) for children in extensions.values()}
        if expected_extensions is None:
            expected_extensions = signatures
        elif signatures != expected_extensions or means.keys() != all_means.keys():
            raise ValueError("the index panels disagree on the possible conditional reference laws")
        for key,values in means.items():
            row = all_means.setdefault(key,{})
            for pair,law in values.items():
                if row.setdefault(pair,law) != law:
                    raise ValueError("a shared index pair changes law between panels")
        panels += 1
    keys = sorted(all_means)
    identifiers = {key:i for i,key in enumerate(keys)}
    extensions = {i:{identifiers[key] for key in subset} for i,subset in enumerate(expected_extensions)}
    means = [tuple(map(dict,key)) for key in keys]
    groups,pure = group_child_means(means,extensions,threshold)
    laws,extended = {},{}
    for root,members in groups.items():
        triangle = [set(),set()]
        full = [set(),set()]
        for j in members:
            for pair,arms in all_means[keys[j]].items():
                for side,law in enumerate(arms):
                    tokens = [token for token,_ in law]
                    full[side].update(tokens)
                    if pair in reference_pairs:
                        triangle[side].update(tokens)
        fresh = [Counter(),Counter()]
        for pair in reference_pairs:
            for side,law in enumerate(all_means[keys[root]][pair]):
                for token,mass in law:
                    fresh[side][token] += mass/len(reference_pairs)
        key = tuple(map(frozenset,triangle))
        larger = tuple(map(frozenset,full))
        if key in laws and (laws[key] != tuple(fresh) or extended[key] != larger):
            raise ValueError("distinct recovered classes share their entire triangle support")
        laws[key],extended[key] = tuple(fresh),larger
    if not laws:
        raise ValueError("no separated oriented parent class")
    return IndexedViews(laws,extended,panels,len(keys),pure)
