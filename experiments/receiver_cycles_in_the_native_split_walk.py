"""Exact minimum printed loss certified by occupied Q clones and their P receiver shields."""

from fractions import Fraction as F
from functools import cache

from surviving_q_outlets_in_the_split_walk import comparison_rows
from two_incoming_sources_on_the_split_expander import SCALE, poisson_weights, stochastic_step


def receiving_cycles(k, arcs):
    """Orient each Q edge from its third-matching recipient to its fourth."""
    if len(arcs) != 4*k:
        raise ValueError("expected four matching lanes")
    left, right = dict(arcs[2*k:3*k]), dict(arcs[3*k:])
    inverse = {p:q for q,p in left.items()}
    unused = set(left)
    cycles = []
    while unused:
        first = q = min(unused)
        cycle = []
        while q in unused:
            unused.remove(q)
            cycle.append(q)
            q = inverse[right[q]]
        if q != first or len(cycle) < 2:
            raise ValueError("the two receiving matchings must be disjoint bijections")
        cycles.append(tuple(cycle))
    return tuple(cycles)


def edge_evidence(pair):
    """The two integers contain six clone bits followed by the two shield bits."""
    a,b = pair
    x,y = a & 63,b & 63
    present = bool(x or y)
    strong = bool((x and y) or ((x | y) & 48))
    return present,strong,(a | b) >> 6


def selected_sites(cycle, pairs):
    """Return the minimizing active P vertices, indexed by the Q edge to their right."""
    edges = [edge_evidence(pairs[q]) for q in cycle]
    n = len(cycle)
    gap = next((i for i,e in enumerate(edges) if not e[0]),None)
    if gap is None:
        return set(cycle)
    active = set()
    component = []
    mark = bool(edges[gap][2] & 2)
    for offset in range(1,n+1):
        i = (gap+offset) % n
        present,strong,shields = edges[i]
        component.append(cycle[i])
        if present:
            mark = mark or strong or bool(shields)
        else:
            if mark or shields & 1:
                active.update(component)
            component = []
            mark = bool(shields & 2)
    return active


def minimum_extension(k, arcs, model, pairs):
    """Return a native minimizing assignment including all raw pads, and its loss."""
    cycles = receiving_cycles(k,arcs)
    left, right = dict(arcs[2*k:3*k]), dict(arcs[3*k:])
    active = set()
    for cycle in cycles:
        active.update(left[q] for q in selected_sites(cycle,pairs))
    loss = len(active)
    word = [0]*model.sites
    for p in active:
        for bit in model.fibers[2*p+1][3:7]:
            word[bit-1] = 1
    for q,(a,b) in pairs.items():
        missing = int(left[q] not in active)+int(right[q] not in active)
        for lane,lower in enumerate((a & 63,b & 63)):
            if not lower:
                continue
            mask = 15 if missing == 2 and not lower & 48 else 63
            loss += 1 if mask == 15 else missing
            for slot,bit in enumerate(model.fibers[2*q+lane+1]):
                word[bit-1] = (mask>>slot)&1
    return word,loss


def unmarked_probabilities(left,right):
    """Five probabilities for an edge from its two independent 256-state laws."""
    parts = []
    for law in (left,right):
        empty = [law[h*64] for h in range(4)]
        weak = sum(law[1:16])
        parts.append((sum(empty),empty[0]+empty[2],empty[0]+empty[1],empty[0],weak))
    a,b = parts
    return (a[0]*b[0],a[1]*b[1],a[2]*b[2],a[3]*b[3],a[4]*b[3]+a[3]*b[4])


def expected_minimum(cycles, probabilities):
    """Sum the probabilities that each P vertex begins an unmarked path."""
    mean = 0
    for cycle in cycles:
        rows = [probabilities[q] for q in cycle]
        # Compose x -> no_left + weak*x in cyclic order, omitting the starting gap.
        suffix = [(0,1)]
        for _,no_left,_,_,weak in reversed(rows):
            value,scale = suffix[-1]
            suffix.append((no_left+weak*value,weak*scale))
        prefix,product = 0,1
        unmarked = 0
        for i,(_,no_left,no_right,neither,weak) in enumerate(rows):
            value,scale = suffix[len(rows)-i-1]
            unmarked += no_right*(value+scale*prefix)+neither*scale*product
            prefix += product*no_left
            product *= weak
        mean += len(rows)-unmarked
    return mean


def unmarked_moment(cycles, probabilities, z):
    """Exact generating function of k minus the minimum, with heterogeneous edge laws."""
    moment = 1
    for cycle in cycles:
        a,b,c,d = 1,0,0,1
        weak_product = 1
        for q in cycle:
            _,left,right,neither,r = probabilities[q]
            e,f = r+right+(z-1)*neither,1-r-right+(z-1)*(left-neither)
            g,h = right,1-right
            a,b,c,d = a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
            weak_product *= r
        moment *= a+d-weak_product
    return moment


def uniform_losses(dl,dr,both,r,length):
    """Closed form per P vertex on an iid receiver cycle, including its infinite limit."""
    k = dl*dr/(1-r)
    return 1-k+(k-both)*r**(length-1) if length is not None else 1-k


def one_core_groups(values):
    return [sum(values[i] for i in (0,128)),sum(values[i] for i in (0,64)),
            values[0],sum(values[1:16])]


def core_laws(deadline,grid,initial=50):
    rates = comparison_rows()
    transpose = [[] for _ in rates]
    for i,row in enumerate(rates):
        for j,w in row:
            transpose[j].append((i,w))
    weights = poisson_weights(grid)
    state = [0]*256
    state[initial] = SCALE
    yield state
    for _ in range(deadline*grid):
        state = stochastic_step(state,transpose,weights)
        yield state


def continuous_curve(deadline=48,grid=128):
    """Outward bounds on every continuous subinterval from time zero through deadline."""
    laws = core_laws(deadline,grid)
    state = next(laws)
    # For any indicator, |d^2 E I /dt^2| <= 2*(16/3)^2 by uniformization.
    interpolation = F(64,9*grid*grid)
    for j,new_state in enumerate(laws):
        previous = one_core_groups(state)
        old_missing = SCALE-sum(state)
        state = new_state
        current = one_core_groups(state)
        missing = SCALE-sum(state)
        # All values are lower bounds. Unallocated probability bounds every event error.
        low = [max(F(0),F(min(x,y),SCALE)-interpolation) for x,y in zip(previous,current)]
        high = [min(F(1),F(max(x+old_missing,y+missing),SCALE)+interpolation)
                for x,y in zip(previous,current)]
        yield F(j,grid),low,high


def homogeneous_bounds(values,length):
    a,b,c,h = values
    return uniform_losses(a*a,b*b,c*c,2*c*h,length)


@cache
def spectrum():
    rows = comparison_rows()
    reachable = {255}
    stack = [255]
    while stack:
        row = rows[stack.pop()]
        for j,w in row:
            if w and j%64 and j not in reachable:
                reachable.add(j)
                stack.append(j)
    rates = {i:[(j,w) for j,w in rows[i] if j in reachable] for i in reachable}
    v = dict.fromkeys(reachable,1<<64)
    for _ in range(2600):
        u = {i:sum(w*v[j] for j,w in row) for i,row in rates.items()}
        largest = max(u.values())
        v = {i:(x << 64)//largest for i,x in u.items()}
    ratios = [F(sum(w*v[j] for j,w in row),v[i]) for i,row in rates.items()]
    return rates,v,(16-max(ratios))/3,(16-min(ratios))/3
