"""Compute native words by coupling disjoint received literal pairs on linear stars."""

from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb

import networkx as nx

from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


@cache
def critical_tails(fixed, single, double):
    """All fifteen tail numerators, with common denominator 4^15."""
    masses = [1]
    for modulus in [2]*single + [4]*double:
        following = [0]*(len(masses)+1)
        for i, mass in enumerate(masses):
            following[i] += (modulus-1)*mass
            following[i+1] += mass
        masses = following
    denominator = 2**single * 4**double
    scale = 4**15 // denominator
    return tuple(scale*sum(masses[max(0,k-fixed):]) for k in range(1,16))


def residual(i,j):
    return Fraction(sum(a*b for a,b in zip(critical_tails(0,0,i),critical_tails(0,0,j))),4**30)


def linear_banks(stars):
    """Validate the physical sites and check overlaps before treating literals independently."""
    banks = []
    hosts = defaultdict(list)
    for index, (pivot, rows) in enumerate(stars.items()):
        arms = [[],[]]
        sites = set()
        for p,a,b in rows:
            if abs(p)!=pivot or abs(a)==abs(b) or abs(a) in sites or abs(b) in sites:
                raise ValueError("each star must contain sixty distinct exterior sites")
            sites.update((abs(a),abs(b)))
            arms[p<0].append((a,b))
        if list(map(len,arms))!=[15,15] or sites.intersection(stars):
            raise ValueError("expected disjoint pivot roles and two fifteen-row banks")
        prior = set()
        for v in sites:
            if prior.intersection(hosts[v]):
                raise ValueError("two different physical stars share more than one site")
            prior.update(hosts[v])
            hosts[v].append(index)
        banks.append(arms)
    if not banks:
        raise ValueError("empty star list")
    return banks,hosts


@cache
def best_cap(degree):
    """Maximize the proved matching density using the exact binomial excess."""
    if degree<1:
        raise ValueError("positive degree required")
    tail = excess = 0
    best = (Fraction(0),degree)
    for t in range(degree,-1,-1):
        kept = 15 - Fraction(60*excess,degree*2**degree)
        best = max(best,(kept/(t+1),t))
        tail += comb(degree,t)
        excess += tail
    return best


def bank_matching(banks, hosts, *, concentrate=True):
    degree = max(map(len,hosts.values()))
    graph = nx.Graph()
    cap = degree
    if concentrate:
        _,cap = best_cap(degree)
    remaining = {v:len(stars) for v,stars in hosts.items()}
    selected = Counter()

    @cache
    def excess(current,free):
        # All entries use denominator 2^degree.
        return (sum(max(current+i-cap,0)*comb(free,i) for i in range(free+1))
                << (degree-free))

    for arms in banks:
        choices = (0,1)
        if concentrate:
            deltas = []
            for pairs in arms:
                diff = 0
                for edge in pairs:
                    for lit in edge:
                        v = abs(lit)
                        remaining[v] -= 1
                        diff += excess(selected[v]+1,remaining[v])-excess(selected[v],remaining[v])
                deltas.append(diff)
            choices = (int(deltas[1]<deltas[0]),)
        for bank in choices:
            for a,b in arms[bank]:
                u,v = abs(a),abs(b)
                graph.add_edge(u,v,difference=1^(a<0)^(b<0))
                selected[u] += 1
                selected[v] += 1
    before = graph.number_of_edges()
    initial_excess = sum(max(n-cap,0) for n in selected.values())
    for v in graph:
        for other in list(graph[v])[:max(0,graph.degree(v)-cap)]:
            graph.remove_edge(v,other)
    kept = graph.number_of_edges()
    if kept < before-initial_excess:
        raise ArithmeticError("edge pruning exceeded the charged site excess")
    matching = nx.max_weight_matching(graph,maxcardinality=True)
    if (cap+1)*len(matching) < kept:
        raise ArithmeticError("maximum matching violates the simple-graph density bound")
    return {(min(u,v),max(u,v)):graph[u][v]["difference"] for u,v in matching}, (cap,before,kept)


class CoupledLoss:
    def __init__(self,banks,hosts,matching):
        self.banks = []
        self.coords = {v:(v,0) for v in hosts}
        for (u,v),difference in matching.items():
            self.coords[v] = (u,difference)
        self.stars = defaultdict(set)
        for i,arms in enumerate(banks):
            star = [[],[]]
            for bank,pairs in enumerate(arms):
                for a,b in pairs:
                    u,du = self.coords[abs(a)]
                    v,dv = self.coords[abs(b)]
                    fa,fb = du^(a<0), dv^(b<0)
                    if u==v:
                        if fa==fb:
                            raise ValueError("the matched literals must be opposite")
                        continue
                    star[bank].append(((u,fa),(v,fb)))
                    self.stars[u].add(i)
                    self.stars[v].add(i)
            self.banks.append(star)
        self.roots = sorted({u for u,_ in self.coords.values()})

    def local(self,i,pins):
        counts = [[[0,0,0],[0,0,0]] for _ in range(2)]
        for bank,pairs in enumerate(self.banks[i]):
            for (u,fa),(v,fb) in pairs:
                x,y = pins.get(u),pins.get(v)
                free = (x is None)+(y is None)
                for flip in (0,1):
                    if (x is None or (x^flip)==fa) and (y is None or (y^flip)==fb):
                        counts[flip][bank][free] += 1
        return tuple(sum(x*y for x,y in zip(critical_tails(*a),critical_tails(*b)))
                     for a,b in counts)

    def fill(self,balanced):
        pins = {}
        local = [self.local(i,pins) for i in range(len(self.banks))]
        totals = tuple(map(sum,zip(*local)))
        start = totals[0]
        if start!=totals[1]:
            raise ArithmeticError("fair complement means differ")
        variance = 0
        for u in self.roots:
            affected = sorted(self.stars[u])
            variance += len(affected)**2
            pins[u]=0
            zero = [self.local(i,pins) for i in affected]
            change = [sum(v[k]-local[i][k] for i,v in zip(affected,zero)) for k in (0,1)]
            options = [tuple(t+a for t,a in zip(totals,change)),
                       tuple(t-a for t,a in zip(totals,change))]
            def priority(pair):
                if balanced:
                    return sum(max(0,t-start)**2 for t in pair),max(pair),sum(pair)
                return sum(pair),max(pair)
            bit = int(priority(options[1])<priority(options[0]))
            pins[u] = bit
            for i,v in zip(affected,zero):
                local[i] = tuple(2*t-a for t,a in zip(local[i],v)) if bit else v
            totals = options[bit]
        scale = 4**30
        if any(t%scale for t in totals):
            raise ArithmeticError("nonintegral fully determined loss")
        if balanced:
            if 2*sum(max(0,t-start)**2 for t in totals)>variance*scale**2:
                raise ArithmeticError("complement deviation exceeds its deterministic bound")
        elif sum(totals)>2*start:
            raise ArithmeticError("conditional sum increased")
        bits = {v:pins[u]^d for v,(u,d) in self.coords.items()}
        return bits,tuple(t//scale for t in totals),Fraction(start,scale),variance


def fitted_matching(banks,hosts,mode):
    if mode == "independent":
        matching,stats = {},None
    elif mode == "reciprocal":
        from reciprocal_degree_matching_on_linear_sat_stars import ReciprocalBankMatching
        matching,stats = ReciprocalBankMatching(banks,hosts).compute()
    elif mode in ("both banks","one bank"):
        matching,stats = bank_matching(banks,hosts,concentrate=(mode=="one bank"))
    else:
        raise ValueError("unknown matching policy")
    law = CoupledLoss(banks,hosts,matching)
    best = None
    for balanced in (False,True):
        bits,costs,mean,variance = law.fill(balanced)
        key = (sum(16*c>=45*len(banks) for c in costs),max(costs),sum(costs))
        if best is None or key<best[0]:
            best = key,bits,costs
        if not key[0]:
            break
    return best,(len(matching),stats,mean,variance)


def numbered_matching_pair(printed, *, mode="best"):
    """Return two complete anchor-zero words selected by the number of strict passes."""
    printed = tuple(printed)
    source,decorated = record_from_native(printed)
    stars = {s.pivot:source.rows[30*j:30*j+30] for j,s in enumerate(source.stars)}
    banks,hosts = linear_banks(stars)
    modes = ("one bank","reciprocal") if mode=="best" else (mode,)
    best = None
    for policy in modes:
        item = fitted_matching(banks,hosts,policy)
        if best is None or item[0][0]<best[0][0]:
            best = item
        if best[0][0][1]==0:
            break
    (_,bits,costs),stats = best
    physical = {abs(v):abs(v) for row in printed for v in row}
    outputs = tuple(complete_literal_word(printed,source.rows,decorated,physical,stars,
                                          {v:x^flip for v,x in bits.items()})
                    for flip in (0,1))
    if tuple(c for _,c in outputs)!=costs:
        raise ArithmeticError("coupled losses disagree with the original native clauses")
    return outputs,stats
