"""Recover an original strict word from a supplied nearby labelled graph cut space."""

from dataclasses import dataclass
from fractions import Fraction

from graphic_row_syndromes_on_signed_pivot_clauses import indices,word_with_parities
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from signed_cut_decoding_when_original_rows_are_graphic import signed_graph_word,tree_signs
from signed_population_classes_on_robust_row_inputs import loss
from singer_sat_interfaces import echelon


def remainder(value,basis):
    """The linear normal form modulo a highest-pivot binary echelon basis."""
    free = 0
    while value:
        i = value.bit_length()-1
        if i in basis:
            value ^= basis[i]
        else:
            free |= 1 << i
            value ^= 1 << i
    return free


def extend_basis(basis,words):
    """Keep original generators that extend the supplied space."""
    joined = dict(basis)
    added = []
    for word in words:
        r = word
        while r and r.bit_length()-1 in joined:
            r ^= joined[r.bit_length()-1]
        if r:
            joined[r.bit_length()-1] = r
            added.append(word)
    return added


def repair_basis(syndromes,vertices):
    """Track the original independent light vertices selected at each pivot."""
    rows = {}
    for i in vertices:
        val,tag = syndromes[i],1 << i
        while val:
            q = val.bit_length()-1
            if q not in rows:
                rows[q] = val,tag
                break
            v,t = rows[q]
            val,tag = val^v,tag^t
    return rows


def correction(rows,rhs):
    flips = 0
    while rhs:
        q = rhs.bit_length()-1
        if q not in rows:
            return None
        val,tag = rows[q]
        rhs,flips = rhs^val,flips^tag
    return flips


def combine(rows,mask):
    value = 0
    for i in indices(mask):
        value ^= rows[i]
    return value


def span_words(rows):
    """Enumerate a coset transversal in Gray order with polynomial workspace."""
    word = 0
    yield word
    for i in range(1,1 << len(rows)):
        word ^= rows[(i & -i).bit_length()-1]
        yield word


def pinned_cut(edges,target,heavy,pinned,n,*,forest_only):
    """Use one reference vertex for all pinned spins and count the forced errors."""
    anchor = n
    reduced,goals = [],[]
    forced = 0
    for e,(u,v) in enumerate(edges):
        want = (target >> e & 1) ^ (pinned >> u & 1) ^ (pinned >> v & 1)
        u = anchor if u in heavy else u
        v = anchor if v in heavy else v
        if u==v:
            forced += want
        else:
            reduced.append((u,v))
            goals.append(want)
    if 4096*forced>len(edges):
        return None
    dropped = len(edges)-len(reduced)
    reduced.extend([(anchor,n+1)]*dropped)
    goals.extend([0]*dropped)
    if forest_only:
        rounded = tree_signs(reduced,goals)
    else:
        rounded,_ = signed_graph_word(reduced,goals,deterministic=True,early_fraction=Fraction(1,24))
    base = rounded.get(anchor,0)
    return pinned | sum((rounded.get(v,base)^base) << v for v in range(n) if v not in heavy)


@dataclass
class NearbyCut:
    original_defect: int
    graph_defect: int
    errors: int
    light_flips: int
    word: dict
    loss: int


def decode_nearby_graph(rows,model_edges,*,rank_limit=None):
    """The default cap is floor(log2(s+1)), checked from the two actual codes."""
    rows = tuple(tuple(r) for r in rows)
    s = len(rows)
    if not s or any(len(r)!=3 or 0 in r or len({abs(v) for v in r})!=3 for r in rows):
        raise ValueError("expected a nonempty proper signed ternary formula")
    model_edges = tuple(tuple(e) for e in model_edges)
    if len(model_edges)!=s or any(len(e)!=2 for e in model_edges):
        raise ValueError("expected one pair of graph endpoints per original row")
    vertex = {v:i for i,v in enumerate(sorted({v for edge in model_edges for v in edge}))}
    edges = [(vertex[u],vertex[v]) for u,v in model_edges]
    names = sorted({abs(v) for r in rows for v in r})
    where = {v:i for i,v in enumerate(names)}
    site_evals = [0]*len(names)
    stars = [0]*len(vertex)
    masks = []
    for e,(r,(u,v)) in enumerate(zip(rows,edges)):
        mask = 0
        for lit in r:
            i = where[abs(lit)]
            mask |= 1 << i
            site_evals[i] |= 1 << e
        masks.append(mask)
        stars[u] ^= 1 << e
        stars[v] ^= 1 << e
    source = echelon(site_evals)
    cosets = extend_basis(echelon(stars),site_evals)
    checks = [remainder(star,source) for star in stars]
    side_rank = len(echelon(checks))
    limit = (s+1).bit_length()-1 if rank_limit is None else rank_limit
    if max(len(cosets),side_rank)>limit:
        return None
    heavy = {i for i,c in enumerate(checks) if c and 20*side_rank*stars[i].bit_count()>s}
    light_basis = repair_basis(checks,(i for i in range(len(stars)) if i not in heavy))
    target = sum(odd_target(r) << e for e,r in enumerate(rows))
    best = None
    pins = [1 << i for i in sorted(heavy)]

    def trials():
        for forest_only in (True,False):
            for offset in span_words(cosets):
                for pinned in span_words(pins):
                    yield forest_only,offset,pinned

    for forest_only,offset,pinned in trials():
        if correction(light_basis,combine(checks,pinned)) is None:
            continue
        initial = pinned_cut(edges,target^offset,heavy,pinned,len(stars),forest_only=forest_only)
        if initial is None:
            continue
        flips = correction(light_basis,combine(checks,initial))
        if flips is None or flips.bit_count()>side_rank:
            raise ArithmeticError("the feasible side constraint failed to repair")
        labels = offset^combine(stars,initial^flips)
        word = word_with_parities(names,masks,[labels >> i & 1 for i in range(s)])
        actual = sum((sum(word[abs(v)] for v in r)%2) << i for i,r in enumerate(rows))
        errors = (actual^target).bit_count()
        value = loss(rows,word)
        if actual!=labels or value>errors:
            raise ArithmeticError("the repaired cut failed the original literal tests")
        result = NearbyCut(len(cosets),side_rank,errors,flips.bit_count(),word,value)
        if 32*errors<3*s:
            return result
        if best is None or value<best.loss:
            best = result
    return best


def decode_printed(printed,model_edges,*,rank_limit=None):
    """Edges index the recovered source occurrence list in the parser's public order."""
    from recovering_signed_five_row_paths import recover_printed_junctions
    from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word

    printed = tuple(tuple(r) for r in printed)
    source,decorated,mapping = recover_printed_junctions(printed)
    result = decode_nearby_graph(source,model_edges,rank_limit=rank_limit)
    if result is None:
        return None
    return _physical_word(printed,source,decorated,mapping,result.word,result.loss),result
