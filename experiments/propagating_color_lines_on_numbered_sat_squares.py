"""Recover true color domains, eliminate independent four-color sites, and lift a signed Horn word."""

from collections import defaultdict
from itertools import combinations, product

from affine_tables_after_signed_fork_cycles import extend_fork_assignment, lift_fork_bits, received_fork_pair
from binary_low_services_on_numbered_sat import BinaryLowSource
from endpoint_slopes_from_balanced_numbered_sat_planes import complete_square_colors, slope_numbered_pair, square_presentation
from horn_words_from_jointly_implied_exterior_boundaries import prime_orientation
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from implication_pair_selection import solve_binary
from joint_projection_clause_forest import horn_word, minimal_clauses
from minimum_normal_coordinates_on_signed_fork_rings import read_domains
from signed_cocircuits_on_numbered_sat_fork_planes import measured_color_solution, packed_calibrated_words


def compatible(x,y,p,q):
    return x == p or y == q or x^p == y^q


def endpoint_tables(vertices,squares):
    colors = range(4)
    pairs = defaultdict(lambda: set(product(colors,repeat=2)))
    for square in squares:
        if square.slopes is not None:
            edge = square.left,square.right
            p,q = square.slopes
            pairs[edge].intersection_update((x,y) for x,y in product(colors,repeat=2) if compatible(x,y,p,q))
    domains = {v: set(colors) for v in vertices}
    changed = True
    while changed:
        changed = False
        for (a,b),table in pairs.items():
            allowed = [(x,y) for x,y in table if x in domains[a] and y in domains[b]]
            if not allowed:
                raise ValueError("the measured pair has no remaining color")
            for i,v in enumerate((a,b)):
                keep = {pair[i] for pair in allowed}
                if keep != domains[v]:
                    domains[v] = keep
                    changed = True
    tables = {}
    for edge,allowed in pairs.items():
        a,b = edge
        table = set(product(domains[a],domains[b]))
        if not table <= allowed:
            tables[edge] = table & allowed
    return {v: tuple(sorted(d)) for v,d in domains.items()},tables


def independent_endpoint_word(domains,tables,record=None,*,fit_tables=None):
    binary = sorted(v for v,d in domains.items() if len(d) == 2)
    indices = {v: i for i,v in enumerate(binary,1)}
    free = {v for v,d in domains.items() if len(d) > 2}
    tests,neighbors,supports = {},defaultdict(dict),{}
    def add(scope,allowed):
        tests[scope] = tests.get(scope,allowed) & allowed
    for (a,b),table in tables.items():
        if a in free and b in free:
            raise ValueError("two free colors share a nontrivial pair constraint")
        if a in free:
            neighbors[a][b] = table
        elif b in free:
            neighbors[b][a] = {(y,x) for x,y in table}
        else:
            scope = indices[a],indices[b]
            allowed = {(i,j) for i,x in enumerate(domains[a]) for j,y in enumerate(domains[b]) if (x,y) in table}
            add(scope,allowed)
    for v in sorted(free):
        ends = sorted(neighbors[v])
        full = set(domains[v])
        supported = {w: tuple({c for c in full if (c,x) in neighbors[v][w]} for x in domains[w])
                     for w in ends}
        supports[v] = supported
        # One restrictive neighbor and one blocker per surviving color certify emptiness.
        largest = max((len(s) for choices in supported.values() for s in choices if s != full),default=0)
        width = min(len(ends),largest+1)
        for subset in combinations(ends,width):
            allowed = {bits for bits in product((0,1),repeat=width)
                       if full.intersection(*(supported[w][b] for w,b in zip(subset,bits,strict=True)))}
            add(tuple(indices[w] for w in subset),allowed)
    clauses = [row for scope,allowed in tests.items() for row in minimal_clauses(scope,allowed)]
    if any(not row for row in clauses):
        raise ValueError("a projected endpoint relation is empty")
    n = len(binary)
    maximum = max(map(len,clauses),default=0)
    heads = 0
    if fit_tables is not None:
        bits = fit_tables(n,tests)
    elif maximum <= 2:
        selected = solve_binary(n,[(row[0],row[-1]) for row in clauses])
        if selected is None:
            raise ValueError("the projected binary clauses are inconsistent")
        bits = {i: int(i in selected) for i in indices.values()}
    else:
        flips = prime_orientation(range(1,n+1),clauses)
        if flips is None:
            raise ValueError("the projected clauses have no common Horn renaming")
        renamed = [tuple(-lit if flips[abs(lit)] else lit for lit in row) for row in clauses]
        heads = sum(len(row) == 3 and any(lit > 0 for lit in row) for row in renamed)
        least = horn_word(n,renamed)
        if least is None:
            raise ValueError("the projected Horn clauses are inconsistent")
        bits = {i: least[i-1]^flips[i] for i in indices.values()}
    word = {v: d[0] for v,d in domains.items() if len(d) == 1}
    word.update((v,domains[v][bits[i]]) for v,i in indices.items())
    for v,supported in supports.items():
        possible = set(domains[v]).intersection(*(choices[bits[indices[w]]] for w,choices in supported.items()))
        if not possible:
            raise ArithmeticError("the projected free-site constraints have no common extension")
        word[v] = min(possible)
    if any((word[a],word[b]) not in table for (a,b),table in tables.items()):
        raise ArithmeticError("the projected word does not extend on an original color pair")
    if record is not None:
        record.update(pinned=sum(len(d)==1 for d in domains.values()), binary=len(binary), free=len(free),
                      arity=maximum, ternaries=sum(len(row)==3 for row in clauses), horn_heads=heads)
    return word


def forced_functionals(marks,record=None,*,fit_tables=None):
    vertices,squares = square_presentation(marks)
    domains,tables = endpoint_tables(vertices,squares)
    colors = independent_endpoint_word(domains,tables,record,fit_tables=fit_tables)
    if record is not None:
        observed = defaultdict(set)
        for s in squares:
            if s.slopes is not None:
                observed[s.left].add(s.slopes[0])
                observed[s.right].add(s.slopes[1])
        record.update(endpoints=len(vertices), squares=len(squares),
                      forced_outside=sum(bool(observed[v]) and not (set(d) & observed[v]) for v,d in domains.items()))
    return complete_square_colors(marks,squares,colors)


def forced_fork_word(counts, record=None, *, fit_tables=None):
    def solve(formula):
        data = read_domains(formula)
        if data is None:
            return None
        names,fixed,equations,holes = data
        def solve_colors(marks,details):
            return forced_functionals(marks,details,fit_tables=fit_tables)
        point = measured_color_solution(equations,holes,solve_colors,record)
        return lift_fork_bits(formula,names,fixed,point)
    return extend_fork_assignment(counts,solve)


def forced_numbered_pair(printed,repetitions):
    printed = tuple(printed)
    new = received_fork_pair(printed,repetitions,forced_fork_word,"propagated square colors")
    if max(new.costs) == 0:
        return new
    old = slope_numbered_pair(printed,repetitions)
    return min((old,new),key=lambda pair: (max(pair.costs),sum(pair.costs)))


def forced_numbered_file(path,repetitions):
    from struct import iter_unpack
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative

    wire = PackedNative(path)
    for candidate in packed_calibrated_words(wire,{"propagated square colors": forced_fork_word}):
        if not max(candidate.costs):
            return candidate
    def choose(counts):
        try:
            word = forced_fork_word(counts)
        except ValueError:
            word = None
        return distinct_or_safe_word(counts) if word is None else word
    pair = wire.triangle_words(choose,BinaryLowSource)
    if pair is not None and not max(pair.costs):
        return pair
    return forced_numbered_pair(iter_unpack("<iii",wire.rows),repetitions)
