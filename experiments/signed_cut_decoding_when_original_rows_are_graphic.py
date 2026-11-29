"""Construct an ordinary word via a graphic representation of the original row vectors."""

from collections import Counter,defaultdict,deque
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from random import SystemRandom

from finite_signed_triangle_rounding import integer_vectors,ldlt_or_direction
from graphic_row_syndromes_on_signed_pivot_clauses import Decoding,graphic_edges,word_with_parities
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,odd_target
from mixed_nae_rounding_at_the_original_clause_cutoff import GaussianQuantiles,conditional_mixed_word,rounded_word
from signed_population_classes_on_robust_row_inputs import loss


def tree_signs(edges,targets):
    adjacency = defaultdict(list)
    for (u,v),b in zip(edges,targets):
        adjacency[u].append((v,b))
        adjacency[v].append((u,b))
    bits = {}
    for start in adjacency:
        if start in bits:
            continue
        bits[start] = 0
        pending = deque([start])
        while pending:
            u = pending.popleft()
            for v,b in adjacency[u]:
                if v not in bits:
                    bits[v] = bits[u]^b
                    pending.append(v)
    return bits


def cut_vectors(edges,targets,start,*,delta=F(1,1024),promise=F(1,4096),step_limit=None):
    """Rational box projections finding a nearly satisfying Gram under the stated promise."""
    vertices = sorted(start)
    index = {v:i for i,v in enumerate(vertices)}
    n = len(vertices)
    coords = list(combinations(range(n),2))
    weights = Counter()
    for (u,v),b in zip(edges,targets):
        if u==v:
            raise ValueError("a nonzero original parity row cannot be a graph loop")
        weights[tuple(sorted((index[u],index[v])))] += 1-2*b
    objective = {e:F(w,len(edges)) for e,w in weights.items() if w}
    required = 1-2*promise
    lattice = ceil(64*(len(coords)+1)/delta**2)
    cap = ceil(16*(len(coords)+1)/delta**2)
    if step_limit is not None:
        cap = min(cap,max(0,step_limit))
    gram = [[F(1-2*(start[u]^start[v])) for v in vertices] for u in vertices]
    for step in range(1,cap+1):
        score = sum(a*gram[i][j] for (i,j),a in objective.items())
        if score<required-delta:
            margin,normal = required-score,objective
        else:
            shifted = [r.copy() for r in gram]
            for i in range(n):
                shifted[i][i] += delta
            factor,direction = ldlt_or_direction(shifted)
            if factor is not None:
                vectors = integer_vectors(factor,1+delta,4096*n)
                return dict(zip(vertices,vectors)),step
            dnorm = sum(a*a for a in direction)
            normal = {(i,j):2*direction[i]*direction[j]/dnorm for i,j in coords
                      if direction[i] and direction[j]}
            margin = -1-sum(a*gram[i][j] for (i,j),a in normal.items())
        norm = sum(a*a for a in normal.values())
        if not norm:
            return None,step
        for (i,j),a in normal.items():
            y = min(1,max(-1,gram[i][j]+margin*a/norm))
            gram[i][j] = gram[j][i] = F(round(y*lattice),lattice)
    return None,cap


def cut_errors(edges,targets,bits):
    return {i for i,((u,v),b) in enumerate(zip(edges,targets)) if bits[u]^bits[v]!=b}


def conditional_cut_word(vectors,edges,targets,atoms):
    """Minimize conditional expected signed edge errors, including projection ties."""
    index = {v:i for i,v in enumerate(vectors,1)}
    numbered = {index[v]:row for v,row in vectors.items()}
    pairs = [(index[u],index[v] if b else -index[v]) for (u,v),b in zip(edges,targets)]
    solved = conditional_mixed_word(numbered,pairs,atoms)
    return {v:solved[i] for v,i in index.items()}


def signed_graph_word(edges,targets,coins=None,*,deterministic=False,early_fraction=F(3,32)):
    """Return a signed cut using conditional expectations or two finite-normal draws."""
    best = tree_signs(edges,targets)
    errors = cut_errors(edges,targets,best)
    if len(errors)<early_fraction*len(edges):
        return best,errors
    vectors,_ = cut_vectors(edges,targets,best)
    if vectors is None:
        return best,errors
    n = len(vectors)
    grid = GaussianQuantiles(32768*n)
    if deterministic:
        for j in range(n):
            word = {v:int(row[j]<0) for v,row in vectors.items()}
            found = cut_errors(edges,targets,word)
            if len(found)<early_fraction*len(edges):
                return word,found
        word = conditional_cut_word(vectors,edges,targets,(grid.quantile(i) for i in range(grid.mesh)))
        found = cut_errors(edges,targets,word)
        return (word,found) if len(found)<len(errors) else (best,errors)
    coins = SystemRandom() if coins is None else coins
    for _ in range(2):
        word = rounded_word(vectors,[grid.draw(coins) for _ in range(n)])
        found = cut_errors(edges,targets,word)
        if len(found)<len(errors):
            best,errors = word,found
    return best,errors


def decode_cographic(rows,coins=None,recognizer=None,force_recognition=False,*,deterministic=False):
    """Recover the graph, read a signed cut and lift it to the original named ternary word."""
    rows = tuple(tuple(r) for r in rows)
    if not rows or any(len(r)!=3 or len({abs(v) for v in r})!=3 or 0 in r for r in rows):
        raise ValueError("expected a nonempty set of proper signed triples")
    names,masks,basis,reps = form_basis(rows)
    edges = graphic_edges(reps,len(basis),recognizer,force_recognition)
    if edges is None:
        return None
    targets = [odd_target(r) for r in rows]
    bits,errors = signed_graph_word(edges,targets,coins,deterministic=deterministic)
    word = word_with_parities(names,masks,[bits[u]^bits[v] for u,v in edges])
    actual = {i for i,(r,b) in enumerate(zip(rows,targets)) if sum(word[abs(v)] for v in r)%2!=b}
    value = loss(rows,word)
    if actual!=errors or value>len(errors):
        raise ArithmeticError("signed graph assignment failed its original checks")
    return Decoding(len(rows)-len(basis),errors,word,value)


def decode_printed(printed,coins=None,recognizer=None,*,deterministic=False):
    from recovering_signed_five_row_paths import recover_printed_junctions
    from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word

    printed = tuple(tuple(r) for r in printed)
    source,decorated,mapping = recover_printed_junctions(printed)
    result = decode_cographic(source,coins,recognizer,deterministic=deterministic)
    if result is None:
        return None
    return _physical_word(printed,source,decorated,mapping,result.word,result.loss),result
