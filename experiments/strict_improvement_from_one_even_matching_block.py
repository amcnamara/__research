"""Construct strict ordinary-clause passage after keeping disjoint positive triples."""

from collections import Counter
from itertools import product

from pricing_reused_hard_rows_on_the_untouched_regular_host import reuse_coset, loss


def odd_linear_word(names, blocks, coefficients):
    """Minimize a linear form in the binary bits with odd parity on every listed triple."""
    word = {v:int(coefficients.get(v,0)<0) for v in names}
    for block in blocks:
        if sum(word[v] for v in block)%2==0:
            v = min(block,key=lambda u:(abs(coefficients.get(u,0)),u))
            word[v] ^= 1
    return word


def matching_pass(rows,reused):
    """Return the affine mean, number of improved matching blocks, and an attained word."""
    rows = tuple(tuple(row) for row in rows)
    scopes = [frozenset(abs(v) for v in row) for row in rows]
    if any(len(row)!=3 or len(s)!=3 or 0 in s for row,s in zip(rows,scopes)):
        raise ValueError("all clauses must be proper signed triples")
    if len(set(scopes))!=len(rows):
        raise ValueError("every unsigned scope must be distinct")
    free = set(reused)
    if not free.issubset(range(len(rows))) or any(min(rows[i])<=0 for i in free):
        raise ValueError("the specified rows must be positive")
    blocks = {i:scopes[i] for i in free}
    owner = {v:i for i,s in blocks.items() for v in s}
    if len(owner)!=3*len(free):
        raise ValueError("retained triples must be disjoint")
    mean,gain,word = reuse_coset(rows,free)
    if gain or len(rows)==len(free):
        return mean,0,word

    # On the flat odd space each paid triple uses two sites of a unique retained block.
    owned = {i:[] for i in free}
    others = {i:set() for i in free}
    negative = {}
    for j,(row,scope) in enumerate(zip(rows,scopes)):
        if j in free:
            continue
        counts = Counter(owner[v] for v in scope if v in owner)
        block, = (i for i,k in counts.items() if k==2)
        outside, = scope-blocks[block]
        omitted, = blocks[block]-scope
        internal_product = (-1)**sum(v<0 and abs(v)!=outside for v in row)
        owned[block].append((omitted,outside,internal_product,-outside in row))
        others[block].add(owner.get(outside,("singleton",outside)))
        if max(row)<0:
            negative[block] = omitted
    if not negative:
        raise ArithmeticError("a positive constant odd loss must charge the all-one word")

    # Select disjoint closed neighborhoods in the graph of block interactions.
    adjacency = {i:set(neighbors) for i,neighbors in others.items()}
    for i,neighbors in others.items():
        for j in neighbors:
            adjacency.setdefault(j,set()).add(i)
    used,selected = set(),[]
    for i in sorted(negative):
        neighborhood = adjacency[i] | {i}
        if not neighborhood & used:
            selected.append(i)
            used.update(neighborhood)
    names = set().union(*scopes)
    word = dict.fromkeys(names,1)
    for i in selected:
        omitted = negative[i]
        terms = [(u,sign,bit) for l,u,sign,bit in owned[i] if l==omitted]
        coeff = {u:sign*(1 if bit else -1) for u,sign,bit in terms}
        local_blocks = [blocks[j] for j in others[i] if j in blocks]
        exterior = {u for _,u,_,_ in owned[i]}.union(*local_blocks)
        for direction in (1,-1):
            outside = odd_linear_word(exterior,local_blocks,{u:direction*c for u,c in coeff.items()})
            value = sum(sign for u,sign,bit in terms if outside[u]==bit)
            if value not in (0,-1):
                break
        else:
            raise ArithmeticError("an equal-sign internal pair must have an improving extremum")
        word.update(outside)
        amplitudes = Counter()
        for l,u,sign,bit in owned[i]:
            if word[u]==bit:
                amplitudes[l] += sign
        sites = sorted(blocks[i])
        candidates = []
        for bits in product(range(2),repeat=3):
            if sum(bits)%2:
                continue
            twice_delta = 2*int(not any(bits))+sum(amplitudes[v]*(1-2*b) for v,b in zip(sites,bits))
            candidates.append((twice_delta,bits))
        delta,bits = min(candidates)
        if delta>=0:
            raise ArithmeticError("all four even patterns missed the strict improvement")
        word.update(zip(sites,bits))
    if loss(rows,word)>mean-len(selected):
        raise ArithmeticError("the simultaneous block improvements did not score")
    return mean,len(selected),word
