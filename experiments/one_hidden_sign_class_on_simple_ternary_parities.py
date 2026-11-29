"""One hidden permutation gauge on simple ternary parity scopes, at the physical loss scale."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, prod

from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate


def parity_clauses(equations):
    for scope, label in equations.items():
        if len(scope) != 3 or len(set(scope)) != 3 or min(scope) <= 0 or label not in (-1, 1):
            raise ValueError("expected proper positive names and a parity sign")
        for forbidden in product((0, 1), repeat=3):
            if (-1)**sum(forbidden) != label:
                yield tuple(-v if b else v for v, b in zip(scope, forbidden))


def read_parities(clauses):
    corners = defaultdict(set)
    for row in clauses:
        if len(row) != 3 or any(type(v) is not int or not v for v in row) or len({abs(v) for v in row}) != 3:
            raise ValueError("expected proper signed ternary clauses")
        scope = tuple(sorted(map(abs, row)))
        sign_mask = frozenset(-v for v in row if v < 0)
        if sign_mask in corners[scope]:
            raise ValueError("repeated corner on a simple parity scope")
        corners[scope].add(sign_mask)
    result = {}
    for scope, forbidden in corners.items():
        signs = {(-1)**len(item) for item in forbidden}
        if len(forbidden) != 4 or len(signs) != 1:
            raise ValueError("expected exactly the four wrong corners of one parity")
        result[scope] = -signs.pop()
    if not result:
        raise ValueError("empty parity source")
    return result


def score(equations, word):
    """Signed excess of satisfied parity checks, using old bits in {0,1}."""
    return sum(label*(-1)**sum(word[v] for v in scope) for scope, label in equations.items())


def cubic_population(n, distance):
    if n < 3 or not 0 <= distance <= n:
        raise ValueError("invalid population of a proper ternary source")
    spin = n-2*distance
    return F(spin**3-(3*n-2)*spin, n*(n-1)*(n-2))


def orbit_loss(equations, gauge, word):
    distance = sum(word[v] != bit for v, bit in gauge.items())
    return (len(equations)-score(equations, gauge)*cubic_population(len(gauge), distance))/2


def supplied_gauge_word(equations, gauge):
    if score(equations, gauge) >= 0:
        return dict(gauge)
    return {v: 1-bit for v, bit in gauge.items()}


def pasch_sets(scopes):
    """Four distinct triples pairwise intersecting once, each of six sites occurring twice."""
    pairs = defaultdict(list)
    for a, b in combinations(sorted(scopes), 2):
        difference = frozenset(a)^frozenset(b)
        if len(difference) == 4:
            pairs[difference].append((a,b))
    for group in pairs.values():
        for (a,b), (c,d) in combinations(group,2):
            if b < c and all(len(set(x)&set(y)) == 1 for x in (a,b) for y in (c,d)):
                yield a,b,c,d


def observed_pasch_sign(equations, limit=256):
    """Choose disjoint tests from the scopes; only their four parity labels are read."""
    used, total, count = set(), 0, 0
    for event in pasch_sets(equations):
        if used.isdisjoint(event):
            used.update(event)
            total += prod(equations[e] for e in event)
            count += 1
            if count == limit:
                break
    return 512*total > 81*count, count, total


def cubic_kernel(scopes, open_ends=False):
    """Recover the graph on checks. For an open pattern join the two singly used names first."""
    at = defaultdict(list)
    for i, row in enumerate(scopes):
        for v in row:
            at[v].append(i)
    ends = sorted(v for v, uses in at.items() if len(uses) == 1)
    if len(ends) != (2 if open_ends else 0) or any(len(uses) > 2 for uses in at.values()):
        return None
    links = [tuple(uses) for uses in at.values() if len(uses) == 2]
    if open_ends:
        links.append(tuple(sorted((at[ends[0]][0], at[ends[1]][0]))))
    if any(i == j for i,j in links) or len(set(links)) != len(links):
        return None
    # Three-edge connectivity also excludes disconnected graphs and single-edge cuts.
    for omitted in combinations(range(len(links)),2):
        adj = [set() for _ in scopes]
        for k,(i,j) in enumerate(links):
            if k not in omitted:
                adj[i].add(j)
                adj[j].add(i)
        reached, pending = {0}, [0]
        while pending:
            fresh = adj[pending.pop()]-reached
            reached.update(fresh)
            pending.extend(fresh)
        if len(reached) != len(scopes):
            return None
    return tuple(ends)


def observed_cubic_sign(equations, order, limit, reliability=F(3,4)):
    if order < 4 or order % 2 or limit < 1:
        raise ValueError("expected an even order at least four and a positive test budget")
    used, count, total = set(), 0, 0
    for event in combinations(sorted(equations),order):
        if used.isdisjoint(event) and cubic_kernel(event) is not None:
            used.update(event)
            total += prod(equations[e] for e in event)
            count += 1
            if count == limit:
                break
    return 2*total > reliability**order*count, count, total


def trim_short_boundaries(scopes, order):
    """Delete all checks in small sets with at most two odd sites, then take a largest component."""
    scopes = tuple(sorted(scopes))
    erased = set()
    for k in range(1, min(order,len(scopes))+1):
        for group in combinations(scopes,k):
            boundary = set()
            for scope in group:
                boundary.symmetric_difference_update(scope)
            if len(boundary) <= 2:
                erased.update(group)
    remaining = set(scopes)-erased
    at = defaultdict(set)
    for scope in remaining:
        for v in scope:
            at[v].add(scope)
    largest, largest_size = set(), 0
    while remaining:
        first = min(remaining)
        pending, component = [first], {first}
        while pending:
            for v in pending.pop():
                fresh = at[v]-component
                component.update(fresh)
                pending.extend(fresh)
        size = len({v for edge in component for v in edge})
        if size > largest_size:
            largest, largest_size = component, size
        remaining.difference_update(component)
    return tuple(sorted(largest)), tuple(sorted(erased))


def critical_test_parameters(density, error=F(1,16), reliability=F(3,4)):
    """A finite even order and number of disjoint tests at any fixed positive scope density."""
    density, error, reliability = map(F, (density,error,reliability))
    if density <= 0 or not 0 < error < 1 or not 0 < reliability <= 1:
        raise ValueError("invalid scope density, error or sign reliability")
    r = 8
    while True:
        t = 2*r
        limit = ceil(32/(error*reliability**(2*t)))
        poisson_lower = (2*density)**t*factorial(r)/(4*t)
        if poisson_lower >= max(2*limit,32/error):
            return t, limit
        r += 1


def estimate_numbered_model(parities, limit=256, *, critical_density=None, error=F(1,16)):
    clauses, gates, rows = recover_source(parities)
    equations = read_parities(clauses)
    if critical_density is None:
        planted, checks, _ = observed_pasch_sign(equations, limit)
    else:
        order, limit = critical_test_parameters(critical_density,error)
        planted, checks, _ = observed_cubic_sign(equations,order,limit)
    estimated_loss = F(len(equations), 8 if planted else 2)
    value, _ = row_estimate(len(clauses), gates, rows, estimated_loss)
    return value, checks, planted


def rooted_pattern(t):
    """The zero name occurs once. All other names occur twice, on a subdivided cubic graph."""
    if t < 3 or not t % 2:
        raise ValueError("expected an odd order at least three")
    vertices = t-1
    if vertices == 2:
        edges = [(0,1)]*3
    else:
        edges = [(i,(i+1) % vertices) for i in range(vertices)]
        edges.extend((i,i+vertices//2) for i in range(vertices//2))
    a,b = edges.pop(0)
    edges.extend(((a,vertices),(vertices,b)))
    tests = [[] for _ in range(t)]
    tests[vertices].append(0)
    for name, (a,b) in enumerate(edges,1):
        tests[a].append(name)
        tests[b].append(name)
    # Start at the lone boundary and then expose the most constrained remaining triangle.
    ordered = [tuple(tests.pop())]
    seen = set(ordered[0])
    while tests:
        i = max(range(len(tests)), key=lambda j: len(seen.intersection(tests[j])))
        row = tuple(tests.pop(i))
        ordered.append(row)
        seen.update(row)
    return tuple(ordered)


def rooted_votes(equations, t):
    """Sum the signed products over injective labeled copies of the entire rooted pattern."""
    pattern = rooted_pattern(t)
    by_subset = defaultdict(list)
    for row in equations:
        for j in range(4):
            for sub in combinations(sorted(row),j):
                by_subset[sub].append(row)
    votes = Counter()

    def visit(index, mapping, occupied, sign):
        if index == len(pattern):
            votes[mapping[0]] += sign
            return
        row = pattern[index]
        pinned = {v: mapping[v] for v in row if v in mapping}
        free = [v for v in row if v not in pinned]
        fixed = set(pinned.values())
        for actual in by_subset[tuple(sorted(fixed))]:
            fresh = set(actual)-fixed
            if occupied.isdisjoint(fresh):
                for order in permutations(sorted(fresh)):
                    visit(index+1, mapping | dict(zip(free,order)), occupied | fresh, sign*equations[actual])

    visit(0, {}, set(), 1)
    return votes


def shuffled_entries(equations, coins):
    width = 64+3*len(equations).bit_length()
    keyed = [(coins.getrandbits(width),j,entry) for j,entry in enumerate(equations.items())]
    return [entry for _,_,entry in sorted(keyed)]


def refine_signs(initial, entries):
    """A fresh triple votes for each of its three named signs."""
    final = Counter()
    for scope, label in entries:
        combined = label*prod(initial[v] for v in scope)
        for v in scope:
            final[v] += combined*initial[v]
    return {v: int(final[v] < 0) if final[v] else int(initial[v] < 0) for v in initial}


def recover_planted_word(equations, t, coins):
    entries = shuffled_entries(equations,coins)
    middle = len(entries)//2
    degrees = rooted_votes(dict(entries[:middle]), t)
    names = {v for row in equations for v in row}
    initial = {v: 1 if degrees[v] >= 0 else -1 for v in names}
    return refine_signs(initial,entries[middle:])


def distinct_parity_sample(n, count, coins, secret=None):
    """Uniform distinct scopes; inputs to the finder can be shuffled arbitrarily."""
    if not 1 <= count <= comb(n,3):
        raise ValueError("invalid number of simple scopes")
    scopes = coins.sample(list(combinations(range(1,n+1),3)), count)
    if secret is None:
        return {row: coins.choice((-1,1)) for row in scopes}
    return {row: (-1)**(sum(secret[v] for v in row)+(coins.randrange(8) == 0)) for row in scopes}
