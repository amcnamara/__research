"""Choose modular SAT phases from the row conditions on independent linear subspaces."""

from collections import defaultdict
from itertools import product

from networkx.utils import UnionFind

from full_support_on_regular_column_directions import echelon
from three_state_phases_from_unordered_signed_sat_prism_clauses import (
    binary_word_by_type, complete_matching_word, independent_majority_word,
    majority_gauge, prism_center_word, three_state_word,
)


def parametrization(rows, sites):
    position = {v:i for i,v in enumerate(sites)}
    eq = []
    for row in rows:
        coefficients = [0] * (len(sites)+1)
        for v,s in row:
            coefficients[position[v]] = 1
            coefficients[-1] += s
        eq.append(coefficients)
    pin = [0] * (len(sites)+1)
    pin[0] = 1
    eq.append(pin)
    reduced, pivots = echelon(eq,len(sites),3)
    if any(r[-1] for r in reduced[len(pivots):]):
        return None
    rank = dict(zip(pivots,reduced,strict=False))
    free = [i for i in range(len(sites)) if i not in rank]
    affine = {}
    for i,v in enumerate(sites):
        if i in rank:
            affine[v] = rank[i][-1], tuple(-rank[i][j] % 3 for j in free)
        else:
            affine[v] = 0, tuple(int(i==j) for j in free)
    return affine, len(free)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True)) % 3


def local_condition(row, affine, level):
    """Return a constraint table on at most two linear forms, or reject a constant row."""
    (v,s),(w,t),_ = row
    x,a = affine[v]
    y,b = affine[w]
    diff = ((x-s-y+t)%3, tuple((j-k)%3 for j,k in zip(a,b,strict=True)))
    base = ((x-s)%3, a)
    forms = (diff,) if level is None else (diff,base)
    nonzero = []
    representations = []
    for _,vector in forms:
        if not any(vector):
            representations.append(None)
            continue
        for i,q in enumerate(nonzero):
            if vector == q or all((a+b)%3 == 0 for a,b in zip(vector,q,strict=True)):
                representations.append((i, 1 if vector==q else 2))
                break
        else:
            representations.append((len(nonzero),1))
            nonzero.append(vector)
    allowed = set()
    for trial in product(range(3),repeat=len(nonzero)):
        values = [(offset + (trial[rep[0]]*rep[1] if rep else 0))%3
                  for (offset,_),rep in zip(forms,representations,strict=True)]
        if values[0]:
            allowed.add(trial)
        elif level is not None:
            common = values[1]
            if any(sign for _,sign in row):
                good = level != (common+1)%3
            else:
                good = level == common
            if good:
                allowed.add(trial)
    # Drop arguments on which the accepted relation is constant.
    keep = [j for j in range(len(nonzero)) if any(tuple((*z[:j],a,*z[j+1:])) not in allowed
            for z in allowed for a in range(3))]
    return tuple(nonzero[j] for j in keep), {tuple(z[j] for j in keep) for z in allowed}


def factor_parameters(conditions, dimension, cap):
    if any(not allowed for _,allowed in conditions):
        return None, (), 0
    constraints = [(vectors,allowed) for vectors,allowed in conditions if vectors]
    vectors = tuple(dict.fromkeys(v for local,_ in constraints for v in local))
    if not vectors:
        return (0,)*dimension, (), 0
    # Pivot columns are an independent basis of all requested linear forms.
    reduced, selected = echelon(zip(*vectors), len(vectors),3)
    rank = len(selected)
    coef = {v:tuple((i,reduced[i][j]) for i in range(rank) if reduced[i][j])
            for j,v in enumerate(vectors)}
    groups = UnionFind(range(rank))
    scored = []
    for local,allowed in constraints:
        coeffs = tuple(coef[v] for v in local)
        support = sorted({i for col in coeffs for i,_ in col})
        groups.union(*support)
        scored.append((support[0], coeffs, allowed))
    parts = sorted((sorted(p) for p in groups.to_sets()), key=min)
    sizes = tuple(map(len,parts))
    tables = defaultdict(list)
    for i,coeffs,allowed in scored:
        tables[groups[i]].append((coeffs,allowed))
    assignment = [0]*rank
    trials = 0
    for indices in parts:
        local = tables[groups[indices[0]]]
        choices = (product(range(3), repeat=len(indices)) if 3**len(indices) <= cap
                   else ((0,)*len(indices),))
        for values in choices:
            trials += 1
            for i,a in zip(indices,values,strict=True):
                assignment[i]=a
            if all(tuple(sum(assignment[i]*a for i,a in col)%3 for col in coeffs) in allowed
                   for coeffs,allowed in local):
                break
        else:
            return None, sizes, trials
    equations = [(*vectors[j],a) for j,a in zip(selected,assignment,strict=True)]
    lift,pivots = echelon(equations,dimension,3)
    assert len(pivots) == rank
    parameters = [0]*dimension
    for i,row in zip(pivots,lift,strict=True):
        parameters[i]=row[-1]
    return tuple(parameters), sizes, trials


def factored_three_state_word(clauses, *, record=None, rainbow_only=False):
    clauses=tuple(tuple(row) for row in clauses)
    if not clauses or any(len(r)!=3 or 0 in r or len(set(map(abs,r)))!=3 for r in clauses):
        raise ValueError("expected nonempty proper signed ternary clauses")
    gauge=majority_gauge(clauses)
    rows=tuple(tuple((abs(lit), int(lit<0)^gauge[abs(lit)]) for lit in row) for row in clauses)
    component=UnionFind(gauge)
    for row in rows:
        component.union(*(v for v,_ in row))
    blocks=defaultdict(list)
    for row in rows:
        blocks[component[row[0][0]]].append(row)
    answer={}
    logs=[]
    for sites in sorted((sorted(p) for p in component.to_sets()),key=min):
        local=blocks[component[sites[0]]]
        result=parametrization(local,sites)
        if result is None:
            return None
        affine,dimension=result
        attempts=[]
        for level in ((None,) if rainbow_only else (None,0,1,2)):
            conditions=[local_condition(r,affine,level) for r in local]
            params,sizes,trials=factor_parameters(conditions,dimension,max(27,len(clauses)))
            attempts.append((level,sizes,trials))
            if params is None:
                continue
            chosen=0 if level is None else level
            phases={v:(c+dot(vec,params))%3 for v,(c,vec) in affine.items()}
            for v in sites:
                answer[v]=int(phases[v]==chosen)^gauge[v]
            if level is None:
                assert all(len({(phases[v]-sign)%3 for v,sign in row})==3 for row in local)
            logs.append(dict(free=dimension,level=level,ranks=sizes,trials=trials,attempts=tuple(attempts)))
            break
        else:
            if record is not None:
                record.update(components=tuple(logs),failed=tuple(attempts))
            return None
    assert all(any(answer[abs(lit)]^(lit<0) for lit in row) for row in clauses)
    if record is not None:
        record.update(components=tuple(logs))
    return answer


def factored_prism_center(price,record=None):
    def select(rows):
        word = factored_three_state_word(rows, record=record)
        if word is None:
            word = three_state_word(rows, record=record)
        if word is None:
            word = binary_word_by_type(rows)
        return independent_majority_word(rows) if word is None else word
    return prism_center_word(price, record, choose=select)


def numbered_factored_three_state_word(printed):
    return complete_matching_word(printed,factored_prism_center)
