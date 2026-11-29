"""Simple typed expander paths, input-checked type rounding, and a coupled six-type signing."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from math import ceil,comb

from certified_moment_bounds_for_edited_ordinary_clauses import ScoreBounds
from critical_size_clause_tables_and_small_boundary_moments import prime
from finite_signed_triangle_rounding import ldlt_or_direction
from hidden_population_symmetry_and_literal_majority import majority_result
from rounding_adversarial_tables_on_one_ternary_support import ordinary_result
from signed_population_classes_on_robust_row_inputs import loss


COUPLED_CORNERS = (3,6,1,3,0,7,2,2,4,5,4,4,7,2,4,4,2,1,6,7)


def parameter_bounds(sigma):
    """A power and prime lower bound. Actual row counts grow quickly with the requested gap."""
    sigma = F(sigma)
    if not 0 < sigma < 1:
        raise ValueError("target singular value must be strictly between zero and one")
    k,rho = 0,F(1)
    while rho > sigma:
        k += 1
        rho *= F(19,20)
    return k,max(3,16**k,ceil(1/sigma**2))


def moves(side, vertex):
    x,y = divmod(vertex,side)
    pairs = ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1),
             (x-2*y,y),(x-2*y-1,y),(x,y-2*x),(x,y-2*x-1))
    return tuple((a%side)*side+b%side for a,b in pairs)+(vertex,)*8


def powered_endpoints(side,power,vertex):
    """One endpoint for each permutation word, including all multiplicities."""
    if side < 2 or power < 0 or not 0 <= vertex < side**2:
        raise ValueError("invalid square, word length, or vertex")
    endpoints = [vertex]
    for _ in range(power):
        endpoints = [target for current in endpoints for target in moves(side,current)]
    return endpoints


def colored_targets(images, color, p):
    """A simple bipartite lift of a list of permutation images, via disjoint parabolas."""
    if len(images)>p or not 0<=color<p*p:
        raise ValueError("color alphabet must contain the word labels")
    x,y = divmod(color,p)
    return tuple(base*p*p+((x+u)%p)*p+(y+u*u+j)%p
                 for j,base in enumerate(images) for u in range(p))


def expander_rows(side,power,p):
    if p<3 or not prime(p) or p<16**power:
        raise ValueError("need an odd prime large enough to label the powered arcs")
    for vertex in range(side**2):
        endpoints = powered_endpoints(side,power,vertex)
        for col in range(p*p):
            yield colored_targets(endpoints,col,p)


def typed_paths(types,neighbors):
    """One unordered proper scope for each pair of exterior neighbors at a center."""
    neighbors = tuple(tuple(row) for row in neighbors)
    n = len(neighbors)
    for a,b,c in combinations(range(types),3):
        for mid,row in enumerate(neighbors):
            for left,right in product(row,repeat=2):
                yield (1+a*n+left,1+b*n+mid,1+c*n+right)


def coupled_clauses(neighbors):
    neighbors = tuple(neighbors)
    n = len(neighbors)
    forbidden = dict(zip(combinations(range(6),3),COUPLED_CORNERS))
    for row in typed_paths(6,neighbors):
        corner = forbidden[tuple((v-1)//n for v in row)]
        yield tuple(-v if corner >> j & 1 else v for j,v in enumerate(row))


def signed_types(clauses):
    """Two canonical refinements, invariant under site and row renumbering."""
    counts = defaultdict(Counter)
    for row in clauses:
        for lit in row:
            counts[abs(lit)][lit>0] += 1
    first = {v:(cnt[False],cnt[True]) for v,cnt in counts.items()}
    profile = defaultdict(Counter)
    for row in clauses:
        for j,lit in enumerate(row):
            others = tuple(sorted((first[abs(x)],x>0) for k,x in enumerate(row) if k!=j))
            profile[abs(lit)][lit>0,others] += 1
    signature = {v:(first[v],tuple(sorted(cnt.items()))) for v,cnt in profile.items()}
    rank = {item:i for i,item in enumerate(sorted(set(signature.values())))}
    return {v:rank[item] for v,item in signature.items()}


def singular_upper(neighbors,precision):
    """Exact rational upper for the nonconstant singular value of a square regular relation."""
    n = len(neighbors)
    d = len(neighbors[0])
    if not d or any(len(row)!=d for row in neighbors):
        raise ValueError("expected nonempty left-regular rows")
    columns = Counter(v for row in neighbors for v in row)
    if len(columns)!=n or any(t!=d for t in columns.values()):
        raise ValueError("expected a square biregular relation")
    if n==d:
        return F(0)
    shared = [[F(len(a & b),d*d)-F(1,n) for b in neighbors] for a in neighbors]
    low,high = F(0),F(1)
    while high-low>precision:
        trial = (high+low)/2
        matrix = [[trial**2-y if i==j else -y for j,y in enumerate(row)] for i,row in enumerate(shared)]
        if ldlt_or_direction(matrix)[0] is None:
            low = trial
        else:
            high = trial
    return high


def layer_error(scopes,groups,precision):
    """Validate one complete rectangle at every middle vertex and certify its two incidences."""
    best = None
    for middle in range(3):
        others = [j for j in range(3) if j!=middle]
        blocks = defaultdict(set)
        for row in scopes:
            blocks[row[middle]].add((row[others[0]],row[others[1]]))
        if set(blocks) != groups[middle]:
            continue
        left = [{a for a,_ in block} for block in blocks.values()]
        right = [{b for _,b in block} for block in blocks.values()]
        if any(len(block)!=len(A)*len(B) for block,A,B in zip(blocks.values(),left,right)):
            continue
        if len(scopes)!=sum(map(len,blocks.values())):
            continue
        try:
            s = singular_upper(left,precision)
            t = singular_upper(right,precision)
        except ValueError:
            continue
        bound = (s+t+s*t)/4
        best = bound if best is None else min(best,bound)
        if best == 0:
            break
    return best


def homogeneous_type_bounds(clauses, *, type_cap=10, precision=F(1,1<<24)):
    """Try an independently verifiable small typed loss table on the received signed rows."""
    if precision <= 0:
        raise ValueError("need positive spectral precision")
    labels = signed_types(clauses)
    groups = defaultdict(set)
    for v,k in labels.items():
        groups[k].add(v)
    if len(groups)>type_cap or len(set(map(len,groups.values())))!=1:
        return None
    layers = defaultdict(list)
    corners = {}
    for row in clauses:
        ordered = sorted(row,key=lambda v:labels[abs(v)])
        types = tuple(labels[abs(v)] for v in ordered)
        if len(set(types))!=3:
            return None
        corner = tuple(int(v<0) for v in ordered)
        if types in corners and corners[types]!=corner:
            return None
        corners[types] = corner
        layers[types].append(tuple(map(abs,ordered)))
    error = F(0)
    for types,rows in layers.items():
        bound = layer_error(rows,[groups[k] for k in types],precision)
        if bound is None:
            return None
        error += len(rows)*bound
    def cost(bits):
        return sum(len(rows) for k,rows in layers.items() if tuple(bits[i] for i in k)==corners[k])
    bits = min(product((0,1),repeat=len(groups)),key=cost)
    word = {v:bits[k] for v,k in labels.items()}
    best = loss(clauses,word)
    if best != cost(bits):
        raise ArithmeticError("type and literal scores differ")
    return ScoreBounds(max(0,ceil(best-error)),best,word,"checked homogeneous path tables",0)


def regular_result(clauses,level,*,pin_budget,**options):
    clauses = tuple(tuple(row) for row in clauses)
    majority_result(clauses)  # validates the received proper signed rows
    typed = homogeneous_type_bounds(clauses)
    if typed is not None and (typed.upper-typed.lower)*(1<<18)<=len(clauses):
        return typed
    generic = ordinary_result(clauses,level,pin_budget=pin_budget,**options)
    if typed is None:
        return generic
    best = min((generic,typed),key=lambda bound:bound.upper)
    return ScoreBounds(max(typed.lower,generic.lower),best.upper,best.word,best.method,generic.iterations)


def pivot_discrepancy(star_size, exterior_count):
    """True unsigned discrepancy lower bounds at the typed and complete triple references."""
    if star_size < 1 or exterior_count < 2*star_size:
        raise ValueError("the matching star uses two different exterior sites per row")
    amplitude = F(comb(2*(star_size//2),star_size//2),4**(star_size//2))
    typed = amplitude-F(2,exterior_count-1)
    return max(F(0),typed),max(F(0),typed/3)
