"""Lift an optimized balanced pivot together with all of its exterior occurrences."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt, prod

from high_girth_near_parity_gap import walk


def star_loss(signed_exterior, word):
    """Minimum over the private pivot. The first half of the rows have positive pivots."""
    if len(signed_exterior) % 4:
        raise ValueError("each pivot sign must have the same number of rows")
    missed = [word[abs(a)] == int(a < 0) and word[abs(b)] == int(b < 0)
              for a,b in zip(signed_exterior[::2],signed_exterior[1::2])]
    half = len(missed)//2
    return min(sum(missed[:half]),sum(missed[half:]))



def product_price(star, probabilities):
    """Mean minimized loss at independent exterior bits with rational one-probabilities."""
    if len(set(map(abs,star)))!=len(star) or len(star)%4:
        raise ValueError("a balanced star on distinct exterior names is required")
    critical=[]
    for a,b in zip(star[::2],star[1::2]):
        critical.append(prod(probabilities[abs(v)] if v<0 else 1-probabilities[v] for v in (a,b)))
    return demand_price(critical)


def demand_price(critical):
    """Expected lesser signed demand for independent rows, positive bank followed by negative."""
    if len(critical) % 2:
        raise ValueError("the two signed sides require equal size")
    half=len(critical)//2
    tails=[]
    for signed_side in (critical[:half],critical[half:]):
        mass=[1]
        for probability in signed_side:
            mass=[(1-probability)*a+probability*b for a,b in zip(mass+[0],[0]+mass)]
        tails.append([sum(mass[j:]) for j in range(1,len(mass))])
    return sum(a*b for a,b in zip(*tails))


def round_product(stars, probabilities):
    """Return exterior bits with at most the measured product-law cost."""
    p=dict(probabilities)
    original=sum(product_price(star,p) for star in stars)
    for site in sorted(p):
        if p[site] in (0,1):
            continue
        relevant=[star for star in stars if site in map(abs,star)]
        p[site]=0
        zero=sum(product_price(star,p) for star in relevant)
        p[site]=1
        one=sum(product_price(star,p) for star in relevant)
        p[site]=int(one<zero)
    word={v:int(value) for v,value in p.items()}
    spent=sum(star_loss(star,word) for star in stars)
    if spent>original:
        raise ArithmeticError("conditional expectation increased the word cost")
    return word,spent,original

def powered_slots(side, start, steps):
    graph = walk(side)
    weights = Counter({start:1})
    for _ in range(steps):
        updated = Counter()
        for site,weight in weights.items():
            for nxt in graph[site]:
                updated[nxt] += weight
        weights = updated
    return weights



def smooth_sections(stars, steps):
    """Emit (parent, signed exterior tuple, multiplicity) using one square cloud per old name."""
    if steps<0:
        raise ValueError("walk length must be nonnegative")
    degrees=Counter(abs(v) for star in stars for v in star)
    starts={}
    sides={}
    next_name=1
    for site,d in sorted(degrees.items()):
        sides[site]=isqrt(d-1)+1
        starts[site]=next_name
        next_name+=sides[site]**2
    used=Counter()
    for j,star in enumerate(stars):
        if len(set(map(abs,star)))!=len(star):
            raise ValueError("repeated exterior site inside a source star")
        options=[]
        for v in star:
            site=abs(v)
            options.append(powered_slots(sides[site],used[site],steps))
            used[site]+=1
        for indices in product(*options):
            lifted=tuple((1 if v>0 else -1)*(starts[abs(v)]+i) for v,i in zip(star,indices))
            yield j,lifted,prod(ends[i] for ends,i in zip(options,indices))

def distinct_star_colors(stars):
    """Distinct colors at every old exterior variable, even for duplicated source patterns."""
    used = defaultdict(set)
    colors = []
    for star in stars:
        sites = list(map(abs,star))
        if len(set(sites)) != len(sites):
            raise ValueError("exterior sites must be distinct within a star")
        forbidden = set().union(*(used[v] for v in sites))
        color = 0
        while color in forbidden:
            color += 1
        colors.append(color)
        for v in sites:
            used[v].add(color)
    return colors


def sample_table(permutation_layers):
    """Return the row tuples, retaining equal-sized groups of rows for each conflict color."""
    return [[tuple(row) for layer in layers for row in zip(*layer,strict=True)]
            for layers in permutation_layers]


def tagged_graph(table):
    graph = defaultdict(set)
    for color,entries in enumerate(table):
        for row, indices in enumerate(entries):
            if len(indices) != len(set(indices)):
                raise ValueError("parallel incidences inside a template tuple")
            node = ("r",color,row)
            for site in indices:
                graph[node].add(site)
                graph[site].add(node)
    return graph


def tree_ball(graph, root, radius):
    """Test the explorations from vertices at distance strictly less than radius."""
    queue = deque([(root,None,0)])
    seen = {root}
    while queue:
        v,parent,depth = queue.popleft()
        if depth == radius:
            continue
        for w in graph[v]:
            if w == parent:
                continue
            if w in seen:
                return False
            seen.add(w)
            queue.append((w,v,depth+1))
    return True


def trim_table(table, radius):
    """Remove repeated-slot rows and roots with a short return, then equalize all colors."""
    proper = [[row for row in rows if len(set(row)) == len(row)] for rows in table]
    graph = tagged_graph(proper)
    retained = [[row for j,row in enumerate(entries) if tree_ball(graph,("r",color,j),radius)]
                for color,entries in enumerate(proper)]
    equal = min(map(len,retained))
    return [rows[:equal] for rows in retained]


def rectangle_error(rows, size):
    """Exact discrepancy certificate for small tables, including unrestricted colorings per slot."""
    if not rows:
        raise ValueError("cannot price an empty color")
    arity = len(rows[0])
    denominator = len(rows) * size**arity
    worst = 0
    for masks in product(range(1<<size),repeat=arity):
        observed = sum(all(mask & (1<<index) for mask,index in zip(masks,row)) for row in rows)
        independent = prod(mask.bit_count() for mask in masks)
        worst = max(worst,abs(observed*size**arity-independent*len(rows)))
    return Fraction(worst,denominator)



def excludes_short_row_dependencies(tuples, size, max_weight):
    """Test the unsigned ternary rows of one star's clone table after trimming."""
    if size < 1 or max_weight < 0:
        raise ValueError("positive alphabet and nonnegative weight required")
    if not tuples or not max_weight:
        return True
    arity = len(tuples[0])
    if arity < 2 or arity % 2:
        raise ValueError("paired exterior slots required for the distance certificate")
    columns = []
    for pivot, row in enumerate(tuples):
        if len(row) != arity or any(not 0 <= x < size for x in row):
            raise ValueError("invalid clone tuple")
        pivot_bit = 1 << (arity*size+pivot)
        for slot in range(0, arity, 2):
            first = 1 << (slot*size+row[slot])
            second = 1 << ((slot+1)*size+row[slot+1])
            columns.append(pivot_bit | first | second)
    # All dependencies have even size, by their private pivot coordinates.
    # Two different short sums agree exactly when their difference is a dependency.
    seen = {0}
    for length in range(1, min(max_weight, len(columns))//2 + 1):
        for subset in combinations(columns, length):
            syndrome = 0
            for column in subset:
                syndrome ^= column
            if syndrome in seen:
                return False
            seen.add(syndrome)
    return True


def find_palette(size, arity, colors, layer_count, radius, retained_count, box_tolerance,
                 *, max_dependency_weight=0):
    """Finite deterministic enumeration at the specified size, with all box certificates checked."""
    if min(size,arity,colors,layer_count,retained_count)<1 or radius<0:
        raise ValueError("positive table parameters and nonnegative radius are required")
    if retained_count>size*layer_count:
        raise ValueError("retained count exceeds the layer size")
    if max_dependency_weight < 0 or (max_dependency_weight and arity % 2):
        raise ValueError("the dependency test needs paired slots and a nonnegative weight")
    orders=tuple(permutations(range(size)))
    for columns in product(orders,repeat=arity*colors*layer_count):
        iterator=iter(columns)
        layers=[[[next(iterator) for _ in range(arity)] for _ in range(layer_count)]
                for _ in range(colors)]
        clean=trim_table(sample_table(layers),radius)
        if len(clean[0])<retained_count:
            continue
        clean=[rows[:retained_count] for rows in clean]
        if max_dependency_weight and not all(
            excludes_short_row_dependencies(rows, size, max_dependency_weight) for rows in clean
        ):
            continue
        if all(rectangle_error(rows,size)<=box_tolerance for rows in clean):
            return clean
    return None

def lift_table(stars, table, size):
    """Return signed exterior records and their parent star indices for a supplied template."""
    colors = distinct_star_colors(stars)
    if max(colors,default=-1) >= len(table) or len({len(t) for t in table}) != 1:
        raise ValueError("need one equal-sized row list for every color in use")
    lifted = []
    for index,(star,color) in enumerate(zip(stars,colors)):
        for indices in table[color]:
            if len(star) != len(indices) or any(not 0 <= j < size for j in indices):
                raise ValueError("invalid template tuple")
            signed = tuple((1 if v>0 else -1)*(1+(abs(v)-1)*size+j)
                           for v,j in zip(star,indices))
            lifted.append((index,signed))
    return lifted


def ordinary_rows(lifted):
    first = max(abs(v) for _,star in lifted for v in star)+1
    rows = []
    for index,(_,star) in enumerate(lifted):
        pivot = first+index
        for j,(a,b) in enumerate(zip(star[::2],star[1::2])):
            rows.append((pivot if 4*j<len(star) else -pivot,a,b))
    return rows


def optimal_word(rows, exterior):
    word = dict(exterior)
    costs = defaultdict(lambda:[0,0])
    for p,a,b in rows:
        counts = costs[abs(p)]
        if word[abs(a)] == int(a<0) and word[abs(b)] == int(b<0):
            counts[p<0] += 1
    for pivot,(positive,negative) in costs.items():
        word[pivot] = int(positive>negative)
    return word
