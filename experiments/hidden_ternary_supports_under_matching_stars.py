"""Find a literal unsigned cubic discrepancy witness against a supplied hidden host."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod


def majority_correlation(k):
    if k < 1:
        raise ValueError("expected a nonempty matching")
    h = k//2
    return F(comb(2*h,h), 4**h)


def cut_correlation(k):
    if k < 1:
        raise ValueError("expected a nonempty matching")
    return F(comb(2*k,k), 4**k)


def ternary_law(rows):
    counts = Counter(tuple(sorted(e)) for e in rows)
    m = counts.total()
    if not m or any(len(e)!=3 or len(set(e))!=3 for e in counts):
        raise ValueError("expected nonempty proper ternary rows")
    return {e:F(n,m) for e,n in counts.items()}


def discrepancy_word(weights, spins):
    return sum(w*spins[a]*spins[b]*spins[c] for (a,b,c),w in weights.items())


def supported_stars(host, reference, stars):
    for law in (host, reference):
        if sum(law.values())!=1 or any(w<0 or len(e)!=3 or tuple(sorted(set(e)))!=e
                                      for e,w in law.items()):
            raise ValueError("expected a normalized law on canonical proper triples")
    weights = {e:F(host.get(e,0))-F(reference.get(e,0)) for e in host.keys()|reference.keys()}
    weights = {e:w for e,w in weights.items() if w}
    out = {}
    for p, matching in stars.items():
        seen = set()
        entries = []
        for pair in matching:
            if len(pair)!=2:
                raise ValueError("expected exterior pairs")
            a,b = sorted(pair)
            if a==b or a in stars or b in stars or a in seen or b in seen:
                raise ValueError("expected a matching off the pivot shore")
            seen.update((a,b))
            w = weights.get(tuple(sorted((p,a,b))),0)
            if w:
                entries.append((a,b,w))
        out[p] = entries
    return weights, out


def expected_cut_score(stars, colors):
    """Each unresolved matching edge crosses independently with probability one half."""
    score = F(0)
    for rows in stars.values():
        certain, unknown = [], []
        for a,b,w in rows:
            if a not in colors or b not in colors:
                unknown.append(abs(w))
            elif colors[a]!=colors[b]:
                certain.append(abs(w))
        u = len(unknown)
        average = F(sum(unknown),u) if u else 0
        fixed = sum(certain)
        for j in range(u+1):
            k = len(certain)+j
            if k:
                score += F(comb(u,j),1 << u)*majority_correlation(k)*(fixed+j*average)
    return score


@lru_cache(maxsize=8192)
def mean_majority(fixed, free):
    """Tie mean zero under independent signs on the free matching edges."""
    return F(sum(comb(free,j)*((fixed+2*j-free>0)-(fixed+2*j-free<0))
                 for j in range(free+1)),1 << free)


def projected_expectation(projected, stars, spins):
    score = F(0)
    for p,a,b,w in projected:
        missing = [v for v in (a,b) if v not in spins]
        part = F(0)
        for signs in product((-1,1),repeat=len(missing)):
            view = spins | dict(zip(missing,signs))
            fixed = free = 0
            for u,v,coef in stars[p]:
                if u in view and v in view:
                    fixed += (1 if coef>0 else -1)*view[u]*view[v]
                else:
                    free += 1
            part += view[a]*view[b]*mean_majority(fixed,free)
        score += w*part/(1 << len(missing))
    return score


def hidden_witness(host, reference, stars):
    """Derandomize the exterior cut, its signs and the four final global gauge choices."""
    weights, matches = supported_stars(host,reference,stars)
    names = {v for e in host.keys()|reference.keys() for v in e}
    names.update(v for rows in matches.values() for a,b,_ in rows for v in (a,b))
    exterior = sorted(names-stars.keys())
    lower = sum(cut_correlation(len(rows))*sum(abs(w) for _,_,w in rows)
                for rows in matches.values() if rows)
    colors = {}
    for v in exterior:
        colors[v] = max((0,1),key=lambda c:expected_cut_score(matches,colors|{v:c}))
    chosen = {p:[row for row in rows if colors[row[0]]!=colors[row[1]]]
              for p,rows in matches.items()}
    projected = []
    for scope,w in weights.items():
        pivots = [v for v in scope if v in matches]
        if len(pivots)==1:
            a,b = (v for v in scope if v!=pivots[0])
            if colors[a]!=colors[b]:
                projected.append((pivots[0],a,b,w))
    spins = {}
    for v in exterior:
        spins[v] = max((-1,1),key=lambda s:projected_expectation(projected,chosen,spins|{v:s}))
    fields = Counter()
    for p,a,b,w in projected:
        fields[p] += w*spins[a]*spins[b]
    spins.update({p:1 if fields[p]>=0 else -1 for p in matches})
    choices = []
    for left,right in product((-1,1),repeat=2):
        word = {v:s*(left*right if v in matches else (left,right)[colors[v]])
                for v,s in spins.items()}
        choices.append((discrepancy_word(weights,word),word))
    score, word = max(choices,key=lambda item:item[0])
    if score<lower:
        raise ArithmeticError("named witness failed the certified discrepancy bound")
    return word, score, lower


def jointly_bipartite(matchings):
    neighbors = {}
    for rows in matchings:
        for a,b,*_ in rows:
            neighbors.setdefault(a,set()).add(b)
            neighbors.setdefault(b,set()).add(a)
    colors = {}
    for start in neighbors:
        if start in colors:
            continue
        colors[start] = 0
        todo = [start]
        while todo:
            u = todo.pop()
            for v in neighbors[u]:
                if v in colors:
                    if colors[v]==colors[u]:
                        return False
                else:
                    colors[v] = 1-colors[u]
                    todo.append(v)
    return True


def full_matching_bound(host, reference, stars):
    """Exact expected signed discrepancy if every relevant three-pivot union is bipartite."""
    weights, matches = supported_stars(host,reference,stars)
    for row in weights:
        if all(v in matches for v in row) and not jointly_bipartite(matches[v] for v in row):
            return None
    return sum(majority_correlation(len(rows))*sum(abs(w) for _,_,w in rows)
               for rows in matches.values() if rows)


def sign(x):
    return (x>0)-(x<0)


def joint_majorities(groups, pins):
    """Integrate up to three local decisions, using tree sums and conditioning on a cycle."""
    h = len(groups)
    if not h:
        return 1
    if h==1:
        known = [sign(w)*pins[a]*pins[b] for a,b,w in groups[0] if a in pins and b in pins]
        return mean_majority(sum(known),len(groups[0])-len(known))
    if any(not group for group in groups):
        return 0
    base = [0]*h
    unary = {}
    edges = {}
    for j,group in enumerate(groups):
        for a,b,w in group:
            coef = sign(w)
            for v in (a,b):
                if v not in pins:
                    unary.setdefault(v,[0]*h)
            if a in pins and b in pins:
                base[j] += coef*pins[a]*pins[b]
            elif a in pins:
                unary[b][j] += coef*pins[a]
            elif b in pins:
                unary[a][j] += coef*pins[b]
            else:
                edges.setdefault((a,b),[0]*h)[j] += coef
    adjacency = {v:[] for v in unary}
    for (a,b),coeff in edges.items():
        adjacency[a].append((b,coeff))
        adjacency[b].append((a,coeff))
    parent = {}
    order = []
    roots = []
    for v in unary:
        if v in parent:
            continue
        roots.append(v)
        parent[v] = None
        todo = [v]
        while todo:
            u = todo.pop()
            order.append(u)
            for t,_ in adjacency[u]:
                if t==parent[u]:
                    continue
                if t in parent:
                    return sum(joint_majorities(groups,pins|{u:s}) for s in (-1,1))/F(2)
                parent[t] = u
                todo.append(t)
    def convolve(a,b):
        out = Counter()
        for x,n in a.items():
            for y,m in b.items():
                out[tuple(s+t for s,t in zip(x,y))] += n*m
        return out
    tables = {}
    for v in reversed(order):
        for s in (-1,1):
            current = {tuple(s*c for c in unary[v]):1}
            for t,coeff in adjacency[v]:
                if parent[t]!=v:
                    continue
                alternatives = Counter()
                for z in (-1,1):
                    for values,n in tables[t,z].items():
                        alternatives[tuple(a+s*z*b for a,b in zip(values,coeff))] += n
                current = convolve(current,alternatives)
            tables[v,s] = current
    total = {tuple(base):1}
    for v in roots:
        alternatives = Counter(tables[v,1])
        alternatives.update(tables[v,-1])
        total = convolve(total,alternatives)
    return F(sum(n*prod(sign(x) for x in values) for values,n in total.items()),1 << len(unary))


def full_expectation(weights, matches, pins):
    total = F(0)
    for e,w in weights.items():
        groups = [matches[p] for p in e if p in matches]
        exterior = [v for v in e if v not in matches]
        unknown = [v for v in exterior if v not in pins]
        local = F(0)
        for bits in product((-1,1),repeat=len(unknown)):
            view = pins | dict(zip(unknown,bits))
            local += prod(view[v] for v in exterior)*joint_majorities(groups,view)
        total += w*local/(1 << len(unknown))
    return total


def full_witness(host, reference, stars):
    """Return a word at least as good as the exact full row expectation, also on short cycles."""
    weights,matches = supported_stars(host,reference,stars)
    expected = full_expectation(weights,matches,{})
    spins = {}
    names = {v for row in host.keys()|reference.keys() for v in row}
    for v in sorted(names-matches.keys()):
        spins[v] = max((-1,1),key=lambda s:full_expectation(weights,matches,spins|{v:s}))
    for p,rows in matches.items():
        s = sign(sum(sign(w)*spins[a]*spins[b] for a,b,w in rows))
        if s:
            spins[p] = s
    for p in sorted(matches.keys()-spins.keys()):
        def expected_score(s):
            view = spins|{p:s}
            return sum(w*prod(view.get(v,0) for v in row) for row,w in weights.items())
        spins[p] = max((-1,1),key=expected_score)
    got = discrepancy_word(weights,spins)
    if got<expected:
        raise ArithmeticError("full rounding fell below its exact initial expectation")
    return spins, got, expected


def planted_matchings(side, k):
    """k layers of distinct, tripartite matching stars inside a regular host."""
    if not 1<=k or side<=2*k or side%2==0:
        raise ValueError("need an odd side greater than twice the number of layers")
    return [tuple((i, side+(i+j)%side, 2*side+(i+2*j)%side) for i in range(side))
            for j in range(k)]
