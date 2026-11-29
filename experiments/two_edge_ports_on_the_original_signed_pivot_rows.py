"""Price pairwise vertex pins that make every two-edge parity a graphic coordinate."""

from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations

from graphic_row_syndromes_on_signed_pivot_clauses import word_with_parities
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from signed_cut_decoding_when_original_rows_are_graphic import signed_graph_word,tree_signs
from signed_population_classes_on_robust_row_inputs import loss
from singer_sat_interfaces import echelon


def support(names):
    odd = set()
    for v in names:
        if v in odd:
            odd.remove(v)
        else:
            odd.add(v)
    return tuple(sorted(odd))


def split_pivots(rows,pivots):
    """Use two distinct hub phases for each pivot; each original row owns one triangle closing edge."""
    pivots = set(pivots)
    names = {abs(lit) for r in rows for lit in r}
    fresh = max(names)+1
    phases = {v:(v,fresh+i) for i,v in enumerate(sorted(pivots))}
    ports = []
    for row in rows:
        p = [abs(lit) for lit in row if abs(lit) in pivots]
        exterior = [abs(lit) for lit in row if abs(lit) not in pivots]
        if len(p)!=1 or len(exterior)!=2 or exterior[0]==exterior[1]:
            raise ValueError("expected one pivot and two distinct exterior sites")
        u,v = phases[p[0]]
        ports.append(((u,exterior[0]),(v,exterior[1])))
    return ports,phases


def minimum_links(forms,limit):
    """Search exactly up to the allowed rank. Contracting two different groups costs one."""
    quads = {support(row) for row in forms}
    if any(len(row) not in (0,2,4) for row in quads):
        raise ValueError("expected even forms of support at most four")
    quads = sorted(row for row in quads if len(row)==4)
    def search(pending,budget):
        if not pending:
            return ()
        counts = Counter(v for row in pending for v in row)
        if len(pending)>max(counts.values())*budget:
            return None
        used = set()
        for row in pending:
            if used.isdisjoint(row):
                used.update(row)
                if len(used)>4*budget:
                    return None
        pairs = list(combinations(pending[0],2))
        pairs.sort(key=lambda e: -sum(e[0] in row and e[1] in row for row in pending))
        for u,v in pairs:
            changed = {tuple(sorted(u if x==v else x for x in row)) for row in pending
                       if u not in row or v not in row}
            tail = search(sorted(changed),budget-1)
            if tail is not None:
                return ((u,v),)+tail
        return None
    for k in range(limit+1):
        chosen = search(quads,k)
        if chosen is not None:
            return chosen
    return None


def fixed_phases(vertices,links,setting):
    adjacency = defaultdict(list)
    for i,(u,v) in enumerate(links):
        value = setting>>i & 1
        adjacency[u].append((v,value))
        adjacency[v].append((u,value))
    mapping = {}
    for root in vertices:
        if root in mapping:
            continue
        mapping[root] = (root,0)
        pending = [root]
        while pending:
            u = pending.pop()
            for v,b in adjacency[u]:
                expected = mapping[u][1]^b
                if v in mapping:
                    if mapping[v]!=(root,expected):
                        raise ValueError("inconsistent pin pattern")
                else:
                    mapping[v] = root,expected
                    pending.append(v)
    return mapping


def signed_form_word(forms,targets,rank_limit=None):
    """Return (minimum link forest, hub potentials, parity error count), or abstain at the cap."""
    forms = tuple(support(row) for row in forms)
    s = len(forms)
    if not s or len(targets)!=s or any(b not in (0,1) for b in targets):
        raise ValueError("expected one binary target per nonempty label list")
    limit = (s+1).bit_length()-1 if rank_limit is None else rank_limit
    links = minimum_links(forms,limit)
    if links is None:
        return None
    vertices = sorted({v for r in forms for v in r})
    best = None
    for forest_only in (True,False):
        for setting in range(1 << len(links)):
            mapping = fixed_phases(vertices,links,setting)
            fixed = 0
            edges,goals = [],[]
            for row,b in zip(forms,targets):
                parts = [mapping[v] for v in row]
                endpoints = support(root for root,phase in parts)
                want = (b+sum(phase for root,phase in parts))%2
                if not endpoints:
                    fixed += want
                elif len(endpoints)==2:
                    edges.append(endpoints)
                    goals.append(want)
                else:
                    raise ArithmeticError("a four-site form survived the proposed link forest")
            if not forest_only and 4096*fixed>s:
                continue
            dummy = 1+max(vertices,default=0)
            m = s-len(edges)
            edges.extend([(dummy,dummy+1)]*m)
            goals.extend([0]*m)
            if forest_only:
                z = tree_signs(edges,goals)
            else:
                z,_ = signed_graph_word(edges,goals,deterministic=True,early_fraction=Fraction(1,24))
            bits = {v:z.get(root,0)^phase for v,(root,phase) in mapping.items()}
            errors = sum(sum(bits[v] for v in r)%2!=b for r,b in zip(forms,targets))
            if best is None or errors<best[2]:
                best = (links,bits,errors)
            if 32*errors<3*s:
                return best
    return best


def evaluations(forms):
    generators = defaultdict(int)
    for e,row in enumerate(forms):
        for v in support(row):
            generators[v] |= 1 << e
    return list(generators.values())


def decode_original(rows,forms,*,rank_limit=None):
    """Check equality of the labelled codes, recover one named original word, and score its clauses."""
    rows = tuple(tuple(r) for r in rows)
    forms = tuple(tuple(r) for r in forms)
    if len(rows)!=len(forms) or any(len(r)!=3 or 0 in r or len(set(map(abs,r)))!=3 for r in rows):
        raise ValueError("expected one form per proper original clause")
    original = evaluations([list(map(abs,r)) for r in rows])
    graph = evaluations(forms)
    rank = len(echelon(original))
    if len(echelon(graph))!=rank or len(echelon(original+graph))!=rank:
        return None
    out = signed_form_word(forms,[odd_target(r) for r in rows],rank_limit)
    if out is None:
        return None
    links,vertices,errors = out
    names = sorted({abs(v) for row in rows for v in row})
    index = {v:i for i,v in enumerate(names)}
    masks = [sum(1 << index[abs(v)] for v in r) for r in rows]
    labels = [sum(vertices[v] for v in support(row))%2 for row in forms]
    word = word_with_parities(names,masks,labels)
    actual = [sum(word[abs(v)] for v in r)%2 for r in rows]
    value = loss(rows,word)
    if actual!=labels or value>errors:
        raise ArithmeticError("the original word disagrees with the graph certificate")
    return links,errors,value,word


def decode_printed(printed,forms,*,rank_limit=None):
    """Forms are supplied in the parser's recovered order of original clause labels."""
    from recovering_signed_five_row_paths import recover_printed_junctions
    from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word

    printed = tuple(tuple(row) for row in printed)
    rows,decorated,mapping = recover_printed_junctions(printed)
    result = decode_original(rows,forms,rank_limit=rank_limit)
    if result is None:
        return None
    _,_,value,word = result
    return _physical_word(printed,rows,decorated,mapping,word,value),result
