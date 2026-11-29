"""Certified propagation rounding for arbitrary rational ternary costs and the two robust prints."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, prod

from certified_moment_bounds_for_edited_ordinary_clauses import ScoreBounds, optimize_moments


@dataclass
class TableBounds:
    lower: F
    upper: F
    word: dict
    rounds: int
    branches: int


def checked_tables(tables):
    normalized = []
    for scope, entries in tables:
        scope = tuple(scope)
        entries = tuple(map(F, entries))
        if len(scope) != 3 or len(set(scope)) != 3 or any(type(v) is not int or v <= 0 for v in scope):
            raise ValueError("a scope needs three distinct positive integer names")
        if len(entries) != 8 or any(value < 0 or value > 1 for value in entries):
            raise ValueError("expected eight costs between zero and one")
        normalized.append((scope, entries))
    if not normalized:
        raise ValueError("expected at least one table")
    return normalized


def clause_tables(clauses):
    for row in clauses:
        if len(row) != 3 or any(type(lit) is not int or lit == 0 for lit in row):
            raise ValueError("expected a proper signed ternary clause")
        forbidden = sum((lit < 0) << j for j,lit in enumerate(row))
        yield tuple(map(abs,row)), tuple(int(bits == forbidden) for bits in range(8))


def walsh_objective(tables):
    names = sorted({v for scope, _ in tables for v in scope})
    at = {v:i for i,v in enumerate(names)}
    total_base = F(0)
    numerator = Counter()
    indexed = []
    for scope, entries in tables:
        indices = tuple(at[v] for v in scope)
        indexed.append((indices, entries))
        total_base += sum(entries)/8
        for subset in range(1,8):
            mask = sum(1 << i for j,i in enumerate(indices) if subset >> j & 1)
            numerator[mask] -= sum((-1)**((subset & b).bit_count()) * cost for b,cost in enumerate(entries))/8
    return names, indexed, total_base, numerator


def spin_given_pins(mu, count, pinned, bits):
    """Exact singleton moments, or None if the local conditioning event has zero mass."""
    terms = [(0,1)]
    for j,i in enumerate(pinned):
        sign = -1 if bits >> j & 1 else 1
        terms += [(mask ^ (1<<i),coef*sign) for mask,coef in terms]
    normalizer = sum(coef*mu[mask] for mask,coef in terms)
    if normalizer < 0:
        raise ValueError("negative conditioning mass")
    if not normalizer:
        return None
    return [F(sum(coef*mu[mask^(1<<i)] for mask,coef in terms), normalizer) for i in range(count)]


def table_loss(tables, word):
    return sum(entries[sum(word[i] << j for j,i in enumerate(scope))] for scope,entries in tables)


def incidence_index(tables, n):
    incident = [[] for _ in range(n)]
    for scope,entries in tables:
        for j,i in enumerate(scope):
            incident[i].append((j,scope,entries))
    return incident


def product_word(incident, spins):
    """Round an independent product of the given singleton marginals by conditional expectation."""
    probs = [(1-x)/2 for x in spins]
    word = []
    for i, occurrences in enumerate(incident):
        if probs[i] == 0 or probs[i] == 1:
            bit = int(probs[i])
        else:
            costs = [F(0),F(0)]
            for j,scope,entries in occurrences:
                for b,cost in enumerate(entries):
                    if cost:
                        mass = prod(probs[v] if b >> h & 1 else 1-probs[v]
                                    for h,v in enumerate(scope) if h != j)
                        costs[b >> j & 1] += cost*mass
            bit = int(costs[1] < costs[0])
        probs[i] = F(bit)
        word.append(bit)
    return word


def propagation_bounds(tables, level, pin_budget, *, accuracy=F(1,1<<25),
                       step_limit=None, enumerate_small=True):
    """Bounds on total table loss, an actual assignment, and optional anytime iteration cap."""
    if pin_budget < 0 or level < 3+pin_budget:
        raise ValueError("reserve a degree-six functional after the requested pins")
    tables = checked_tables(tables)
    names, indexed, base, numerator = walsh_objective(tables)
    n = len(names)
    q = len(tables)
    incident = incidence_index(indexed,n)
    first = product_word(incident,[F(0)]*n)
    best,word = table_loss(indexed,first),first
    if best == 0:
        return TableBounds(F(0),best,dict(zip(names,word)),0,0)
    if enumerate_small and n <= max(12,level):
        word = min(product((0,1),repeat=n),key=lambda x:table_loss(indexed,x))
        best = table_loss(indexed,word)
        return TableBounds(best,best,dict(zip(names,word)),0,0)
    upper,_,mu,rounds = optimize_moments(names,numerator,q,level,accuracy,step_limit,known_upper=base/q)
    lower = max(F(0),base-q*upper)
    branches = 0
    if lower < best:
        for size in range(min(n,pin_budget)+1):
            for pins in combinations(range(n),size):
                for bits in range(1<<size):
                    spins = spin_given_pins(mu,n,pins,bits)
                    if spins is None:
                        continue
                    branches += 1
                    candidate = product_word(incident,spins)
                    cost = table_loss(indexed,candidate)
                    if cost < best:
                        best,word = cost,candidate
                    if best == lower:
                        return TableBounds(lower,best,dict(zip(names,word)),rounds,branches)
    return TableBounds(lower,best,dict(zip(names,word)),rounds,branches)


def ordinary_result(clauses, level, *, pin_budget, **options):
    result = propagation_bounds(clause_tables(clauses),level,pin_budget,**options)
    return ScoreBounds(ceil(result.lower),int(result.upper),result.word,"conditioned Boolean moments",result.rounds)


def unsigned_discrepancy(scopes, names, level, *, accuracy=F(1,1<<20), step_limit=None):
    """Upper and feasible lower bounds for unsigned cubic discrepancy, absolute by oddness."""
    names = tuple(names)
    if len(names) < 3 or len(set(names)) != len(names) or level < 2:
        raise ValueError("a ternary population and moments through degree four are required")
    at = {v:i for i,v in enumerate(names)}
    scopes = tuple(tuple(scope) for scope in scopes)
    if not scopes:
        raise ValueError("empty support")
    N = comb(len(names),3)
    q = len(scopes)
    weights = Counter()
    for scope in scopes:
        if len(scope) != 3 or len(set(scope)) != 3 or any(v not in at for v in scope):
            raise ValueError("scope outside the given population")
        weights[sum(1<<at[v] for v in scope)] += N
    for triple in combinations(range(len(names)),3):
        weights[sum(1<<i for i in triple)] -= q
    upper, feasible, _, _ = optimize_moments(names,weights,q*N,level,accuracy,step_limit)
    return upper,feasible
