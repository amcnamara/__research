"""Read matched exterior groups, align an anchor and repair noisy parity labels by signed cuts."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product

from certified_moment_bounds_for_edited_ordinary_clauses import optimize_moments
from conditioned_hyperplane_for_corrupted_ordinary_clauses import anchored_vectors, conditioned_gram
from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import odd_target, round_affine
from mixed_nae_rounding_at_the_original_clause_cutoff import GaussianQuantiles, conditional_mixed_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from signed_population_classes_on_robust_row_inputs import loss


def read_groups(rows, designation=None):
    stars = role_rows(rows,designation)
    incidence = defaultdict(list)
    for p,star in stars.items():
        for _,a,b in star:
            incidence[abs(a)].append(p)
            incidence[abs(b)].append(p)
    parts = defaultdict(list)
    for a,ps in incidence.items():
        parts[tuple(sorted(ps))].append(a)
    if any(len(part)!=30 for part in parts.values()):
        return None
    classes = {min(part):tuple(sorted(part)) for part in parts.values()}
    owner = {v:u for u,part in classes.items() for v in part}
    transitions = defaultdict(list)
    table = {}
    for p,star in stars.items():
        aligned = []
        for lit,a,b in star:
            if owner[abs(a)]==owner[abs(b)]:
                return None
            if owner[abs(a)]>owner[abs(b)]:
                a,b = b,a
            aligned.append((lit,a,b))
        u,v = (owner[abs(a)] for a in aligned[0][1:])
        if any((owner[abs(a)],owner[abs(b)])!=(u,v) for _,a,b in aligned):
            return None
        perm = {abs(a):abs(b) for _,a,b in aligned}
        if len(perm)!=30 or len(set(perm.values()))!=30:
            return None
        transitions[u].append((v,perm))
        transitions[v].append((u,{b:a for a,b in perm.items()}))
        table[p] = (u,v,aligned)
    return classes,transitions,table


def odd_transport_sets(classes,transitions):
    """Find a smallest odd transported orbit in each connected macrograph."""
    owner = {a:u for u,part in classes.items() for a in part}
    selected,seen = {},set()
    for first in owner:
        if first in seen:
            continue
        orbit = defaultdict(set)
        seen.add(first)
        todo = [first]
        while todo:
            a = todo.pop()
            u = owner[a]
            orbit[u].add(a)
            for _,perm in transitions[u]:
                b = perm[a]
                if b not in seen:
                    todo.append(b)
                    seen.add(b)
        root = owner[first]
        size = len(orbit[root])
        if size%2 and (root not in selected or size<len(selected[root])):
            selected.update(orbit)
    return selected if len(selected)==len(classes) else None


def edge_loss(edges, bits):
    return sum((bits[a]^bits[b])!=b0 for a,b,b0 in edges)


def tree_cuts(edges):
    adjacency = defaultdict(list)
    for a,b,offset in edges:
        adjacency[a].append((b,offset))
        adjacency[b].append((a,offset))
    result = {}
    exact = True
    for start in sorted(adjacency):
        if start in result:
            continue
        def from_root(root):
            bits = {root:0}
            todo = deque([root])
            while todo:
                u = todo.popleft()
                for v,delta in adjacency[u]:
                    if v not in bits:
                        bits[v] = bits[u]^delta
                        todo.append(v)
            return bits
        first = from_root(start)
        component = [(u,v,b) for u in first for v,b in adjacency[u] if u<v]
        best = min((first,dict.fromkeys(first,0)),key=lambda x:edge_loss(component,x))
        cost = edge_loss(component,best)
        if cost:
            for root in first:
                trial = from_root(root)
                h = edge_loss(component,trial)
                if h<cost:
                    best,cost = trial,h
                    if cost==0:
                        break
        if cost and len(first)<=12:
            small = tuple(first)
            trial = min((dict(zip(small,z)) for z in product((0,1),repeat=len(small))),
                        key=lambda x:edge_loss(component,x))
            best = trial
        elif cost:
            exact = False
        result.update(best)
    return result,exact


def signed_graph_word(edges, *, accuracy=F(1,4096), margin=F(1,16), step_limit=None,
                      shortcut=F(1,8)):
    """Verified finite rounding for a possibly frustrated signed 2-XOR multigraph."""
    edges = tuple(edges)
    if not edges or any(a<=0 or b<=0 or a==b or t not in (0,1) for a,b,t in edges):
        raise ValueError("expected nonloop signed edges on positive names")
    best,exact = tree_cuts(edges)
    hi = edge_loss(edges,best)
    if exact or (shortcut is not None and hi<=F(shortcut)*len(edges)):
        return best,hi
    names = sorted(best)
    index = {v:i for i,v in enumerate(names)}
    coeff = Counter()
    for a,b,t in edges:
        coeff[(1 << index[a])^(1 << index[b])] += 1 if not t else -1
    upper,_,mu,_ = optimize_moments(names,coeff,len(edges),1,2*F(accuracy),step_limit,known_upper=1)
    if shortcut is not None and (1-upper)/2>shortcut:
        return best,hi
    gram = conditioned_gram(mu,len(names),(),0)
    vectors,_ = anchored_vectors(names,gram,margin)
    tests = [(a,b if t else -b) for a,b,t in edges]
    n = len(vectors)
    grid = GaussianQuantiles(256*n/F(margin))
    for j in range(n):
        trial = {v:int(vectors[v][j]<0) for v in names}
        h = edge_loss(edges,trial)
        if h<hi:
            best,hi = trial,h
        if hi==0 or (shortcut is not None and hi<=F(shortcut)*len(edges)):
            return best,hi
    bits = conditional_mixed_word(vectors,tests,(grid.quantile(i) for i in range(grid.mesh)))
    h = edge_loss(edges,bits)
    return ({v:bits[v] for v in names},h) if h<hi else (best,hi)


def graphical_word(rows, designation=None):
    """Return a complete word and literal score when the masked groups admit an anchor section."""
    data = read_groups(rows,designation)
    if data is None:
        return None
    classes,transitions,table = data
    transported = odd_transport_sets(classes,transitions)
    if transported is None:
        return None
    representatives = {u:min(part) for u,part in classes.items()}
    edges = []
    base = []
    raw = []
    fixed = {}
    section_names = set()
    for p,(u,v,star) in table.items():
        selected = [row for row in star if abs(row[1]) in transported[u]]
        offset = sum(odd_target(row) for row in selected)%2
        fixed[p] = offset
        singleton = len(selected)==1
        if singleton:
            section_names.update(abs(a) for a in selected[0][1:])
        base.append(star[0])
        raw.extend(star)
        for row in star:
            if not singleton or row!=selected[0]:
                edges.append((abs(row[1]),abs(row[2]),odd_target(row)^offset))
    bits,bad = signed_graph_word(edges)
    bits.update(dict.fromkeys(section_names,0))
    bits.update(fixed)
    names = sorted({abs(x) for row in raw for x in row})
    index = {v:1 << i for i,v in enumerate(names)}
    equations = [(index[v]^index[representatives[u]],bits[v]^bits[representatives[u]])
                 for u,part in classes.items() for v in part if v!=representatives[u]]
    equations.extend((sum(index[abs(x)] for x in row),sum(bits[abs(x)] for x in row)%2) for row in base)
    word,mean = round_affine(raw,names,equations)
    if mean!=F(bad,4):
        raise ArithmeticError("local gauge average differs from the graphical parity count")
    word = optimal_word(raw,word)
    return word,loss(raw,word),bad


def graphical_print(printed, designated_names=None):
    printed = tuple(tuple(row) for row in printed)
    source,decorated,mapping = recover_printed_junctions(printed)
    designation = None
    if designated_names is not None:
        designation = {v for v,image in mapping.items() if abs(image) in designated_names}
        if len(designation)!=len(designated_names):
            raise ValueError("not all designated pivot names were recovered")
    result = graphical_word(source,designation)
    if result is None:
        return None
    raw,cost,bad = result
    return _physical_word(printed,source,decorated,mapping,raw,cost),cost,bad
