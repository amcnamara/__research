"""Reprice the original pivot loss on product flips or a uniform sphere about a signed cut."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb

from exterior_pair_waves_before_pivot_repair import role_rows
from global_exterior_cuts_on_balanced_pivot_rows import global_word, score_cut
from high_girth_tables_for_balanced_pivot_sources import round_product
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


@cache
def side_counts(profile):
    """Count assignments by flips and false exterior pairs on a polarity of one star."""
    counts = {(0,0):1}
    for distance, rows in enumerate(profile):
        for _ in range(rows):
            following = Counter()
            for (flips,critical), weight in counts.items():
                for extra in range(3):
                    fails = int(extra == distance)
                    following[flips+extra,critical] += weight*(comb(2,extra)-fails)
                    if fails:
                        following[flips+extra,critical+1] += weight
            counts = following
    return tuple((a,b,c) for (a,b),c in counts.items() if c)


@cache
def cost_by_flips(first, second):
    """Integer Bernstein coefficients counting actual optimized losses at each local radius."""
    out = [0]*(2*(sum(first)+sum(second))+1)
    for k,c,w in side_counts(first):
        for j,d,v in side_counts(second):
            out[k+j] += w*v*min(c,d)
    return tuple(out)


def cut_profiles(groups, exterior):
    profiles = Counter()
    for rows in groups.values():
        sides = [[0]*3,[0]*3]
        for p,a,b in rows:
            distance = (exterior[abs(a)] ^ (a<0)) + (exterior[abs(b)] ^ (b<0))
            sides[int(p<0)][distance] += 1
        profiles[tuple(sorted(tuple(side) for side in sides))] += 1
    return profiles


def product_mean(profiles, rate):
    q = Fraction(rate)
    if not 0 <= q <= 1:
        raise ValueError("a flip rate must lie in the unit interval")
    total = 0
    for (a,b), count in profiles.items():
        values = cost_by_flips(a,b)
        total += count*sum(v*q**i*(1-q)**(len(values)-1-i) for i,v in enumerate(values) if v)
    return total


def sphere_mean(profiles, sites, radius):
    if not 0 <= radius <= sites:
        raise ValueError("unknown exterior radius")
    total = Fraction(0)
    for (a,b), count in profiles.items():
        values = cost_by_flips(a,b)
        inside = len(values)-1
        if inside > sites:
            raise ValueError("star contains more sites than the exterior")
        for i,v in enumerate(values):
            if i <= radius and inside-i <= sites-radius:
                mass = Fraction(comb(radius,i)*comb(sites-radius,inside-i),comb(sites,inside)*comb(inside,i))
                total += count*v*mass
    return total


def repaired_word(rows, designation=None, rates=(Fraction(1,8),)):
    """Choose a priced product about a certified optimum, then fix every bit by conditional means."""
    rows = tuple(tuple(r) for r in rows)
    groups = role_rows(rows,designation)
    original = global_word(rows,groups)
    if original is None:
        return None
    exterior = {v:bit for v,bit in original.word.items() if v not in groups}
    profiles = cut_profiles(groups,exterior)
    tested = {Fraction(0),Fraction(1)}
    for rate in rates:
        q = Fraction(rate)
        tested.update((q,1-q))
    price,q = min((product_mean(profiles,rate),rate) for rate in tested)
    probabilities = {v:1-q if bit else q for v,bit in exterior.items()}
    stars = [tuple(x for sign in (False,True) for p,a,b in group if (p<0)==sign for x in (a,b))
             for group in groups.values()]
    cut, spent, checked = round_product(stars,probabilities)
    ordered = [row for group in groups.values() for row in group]
    word, costs = score_cut(ordered,cut)
    if checked != price or spent > price or min(costs)>spent:
        raise ArithmeticError("the independent-bit cost disagreed with its signed star calculation")
    return word, min(costs), price, q


def repaired_printed_word(printed, designated_names=None, rates=(Fraction(1,8),)):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    pivots = None if designated_names is None else {v for v,a in mapping.items() if abs(a) in designated_names}
    if designated_names is not None and len(pivots) != len(designated_names):
        raise ValueError("unrecognized pivot site")
    repaired = repaired_word(rows,pivots,rates)
    if repaired is None:
        return None
    word, score, price, rate = repaired
    return _physical_word(printed,rows,decorated,mapping,word,score), score, price, rate
