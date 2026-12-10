"""An explicit conservative Jerrum–Sinclair–Vigoda backend for nonnegative integer port weights."""

from fractions import Fraction
from math import ceil, factorial, prod


def log_bound(value):
    """An integer upper bound for ln(value) when value is at least one."""
    value = Fraction(value)
    return max(1,value.numerator.bit_length()-value.denominator.bit_length()+1)


def proposal(state, i, j):
    """One symmetric Figure 3 proposal. Minus one denotes the unmatched row."""
    if -1 not in state:
        if state[i]!=j:
            return state
        return state[:i]+(-1,)+state[i+1:]
    if state[i]==-1:
        following = list(state)
        if j in state:
            following[state.index(j)] = -1
        following[i] = j
        return tuple(following)
    if j not in state:
        return state[:i]+(j,)+state[i+1:]
    return state


def holes(state):
    if -1 not in state:
        return None
    missing = len(state)*(len(state)-1)//2-sum(state)-1
    return state.index(-1),missing


def activity(state, edges, hole_weights):
    mass = prod(edges[i][j] for i,j in enumerate(state) if j>=0)
    empty = holes(state)
    if empty is not None:
        mass *= hole_weights[empty]
    return mass


def mixed_state(edges, hole_weights, steps, rng):
    state = tuple(range(len(edges)))
    mass = activity(state,edges,hole_weights)
    for _ in range(steps):
        if rng.getrandbits(1):
            i,j = divmod(rng.randrange(len(edges)**2),len(edges))
            following = proposal(state,i,j)
            if following!=state:
                next_mass = activity(following,edges,hole_weights)
                ratio = Fraction(next_mass,mass)
                if ratio>=1 or rng.randrange(ratio.denominator)<ratio.numerator:
                    state,mass = following,next_mass
    return state


def cooling_schedule(matrix, relative):
    n = len(matrix)
    maximum = max(map(max,matrix))
    # The total weight of all permutations using an originally absent edge is at most relative/16.
    floor = Fraction(relative,16*factorial(n)*maximum**n)
    updates = []
    for i,row in enumerate(matrix):
        for j,weight in enumerate(row):
            target = weight or floor
            current = maximum
            while current>target:
                current = max(target,Fraction(4,5)*current)
                updates.append((i,j,current))
    return maximum,floor,updates


def update_phase(hole_weights, counts, used, factor):
    """Estimate the change in the perfect mass and rebalance every hole class for the next edge."""
    full = counts[None]
    ratio = 1-(1-factor)*Fraction(used,full)
    weights = {key:value*Fraction(full,counts[key]) for key,value in hole_weights.items()}
    return ratio,weights


def annealed_permanent(matrix, relative, failure, rng):
    """Permanent FPRAS on feasible nonnegative integer matrices, using conservative mixing bounds."""
    n = len(matrix)
    if not n:
        return 1
    maximum,floor,updates = cooling_schedule(matrix,relative)
    total = factorial(n)*maximum**n
    if not updates:
        return total
    classes = n*n+1
    tolerance = Fraction(relative,512*classes*(len(updates)+1))
    samples = ceil(2*log_bound(2*(classes+1)*(len(updates)+1)/failure)/tolerance**2)
    # Corollary 8 and Theorem 3 for the lazy chain on the complete bipartite graph.
    inverse_phi = 10**6*n**10
    inverse_start = (1+2*n*n)*factorial(n)*(maximum/floor)**n
    steps = 2*inverse_phi**2*(log_bound(inverse_start)+log_bound(2/tolerance))
    edges = [[maximum for _ in range(n)] for _ in range(n)]
    weights = {(i,j):n*maximum for i in range(n) for j in range(n)}
    for i,j,w in updates:
        counts = dict.fromkeys(weights,0)
        counts[None] = used = 0
        for _ in range(samples):
            state = mixed_state(edges,weights,steps,rng)
            key = holes(state)
            counts[key] += 1
            used += int(key is None and state[i]==j)
        if min(counts.values())==0:
            # Accounted for in the confidence parameter. Always terminate on bad randomness.
            return 1
        ratio,weights = update_phase(weights,counts,used,Fraction(w,edges[i][j]))
        total *= ratio
        edges[i][j] = w
    return total
