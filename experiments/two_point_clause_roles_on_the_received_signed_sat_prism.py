"""Infer complementary local words on ordered clauses of the recovered old SAT source."""

from collections import Counter, defaultdict
from itertools import product

from complete_folded_prices_from_three_bipartite_horn_matchings import complete_matching_word
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word, prism_center_word


def majority_gauge(rows):
    signs = Counter(lit for row in rows for lit in row)
    variables = {abs(v) for v in signs}
    if any(signs[v]+signs[-v]!=5 for v in variables):
        raise ValueError("each old site must have five occurrences")
    return {v:int(signs[v]<signs[-v]) for v in variables}


def signed_clause_types(rows):
    """Normalize by each old site's strict occurrence majority, retaining the recovered slots."""
    flip = majority_gauge(rows)
    return [sum(((lit<0)^flip[abs(lit)])<<j for j,lit in enumerate(row)) for row in rows]


def role_equations(rows,types):
    """Express site bits in the type differences and collect all cycle equations."""
    keys = {t:i for i,t in enumerate(sorted(set(types)))}
    edges = defaultdict(list)
    for row,t in zip(rows,types,strict=True):
        first = row[0]
        for slot,lit in enumerate(row[1:]):
            unit = 1<<(1+2*keys[t]+slot)
            value = unit | ((first<0)^(lit<0))
            edges[abs(first)].append((abs(lit),value))
            edges[abs(lit)].append((abs(first),value))
    potentials = {}
    equations = {}
    for root in sorted(edges):
        if root in potentials:
            continue
        potentials[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for w,label in edges[v]:
                new = potentials[v]^label
                if w not in potentials:
                    potentials[w] = new
                    stack.append(w)
                    continue
                check = new^potentials[w]
                while check:
                    i = check.bit_length()-1
                    if i not in equations:
                        equations[i] = check
                        break
                    check ^= equations[i]
    return keys,potentials,tuple(equations.values())


def two_point_roles(rows, *, types=None, record=None):
    """Infer a nonconstant three-bit literal pattern up to complement at each type."""
    rows = tuple(rows)
    types = signed_clause_types(rows) if types is None else tuple(types)
    keys,potentials,checks = role_equations(rows,types)
    # The public signature has eight types. Supplied refinements get logarithmic width.
    if len(keys)>max(8,len(rows).bit_length()):
        raise ValueError("the requested type enumeration exceeds the polynomial budget")
    for trial,choices in enumerate(product((1,2,3),repeat=len(keys)),1):
        bits = 1 | sum(c<<(1+2*i) for i,c in enumerate(choices))
        if any((eq&bits).bit_count()%2 for eq in checks):
            continue
        word = {v:(mask&bits).bit_count()%2 for v,mask in potentials.items()}
        if record is not None:
            record.update(types=len(keys),trials=trial,choices={t:choices[i] for t,i in keys.items()},
                          equations=len(checks))
        return word
    if record is not None:
        record.update(types=len(keys),trials=3**len(keys),equations=len(checks))
    return None


def two_point_prism_center(price,record=None):
    def select(rows):
        found = two_point_roles(rows,record=record)
        if found is None:
            return independent_majority_word(rows)
        return found
    return prism_center_word(price,record,choose=select)


def numbered_two_point_prism_word(printed):
    return complete_matching_word(printed,two_point_prism_center)
