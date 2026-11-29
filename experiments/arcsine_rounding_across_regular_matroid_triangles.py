"""Finite transforms, empirical word pools and compatible backtraces on a tree of codes."""

from fractions import Fraction as F


def odd_weights(terms):
    """Normalized first terms of asin(x), for exponents 1,3,5,... ."""
    if terms<=0:
        raise ValueError("at least one odd power is needed")
    coefficients = [F(1)]
    for j in range(1,terms):
        coefficients.append(coefficients[-1]*F((2*j-1)**2,2*j*(2*j+1)))
    total = sum(coefficients)
    return tuple(x/total for x in coefficients)


def transform(spin,weights):
    value = F(0)
    for c in reversed(weights):
        value = c+spin**2*value
    return spin*value


def signs(word,width):
    return tuple(1-2*((word>>j)&1) for j in range(width))


def means(law,width):
    return tuple(sum(p*(1-2*((x>>j)&1)) for x,p in law.items()) for j in range(width))


def spread_pool(wanted,price,count):
    """Choose true words by linear minimization at the cumulative spin discrepancy."""
    width = len(wanted)
    discrepancy = [F(0)]*width
    words = []
    for _ in range(count):
        x = price(discrepancy)
        realized = signs(x,width)
        if sum(a*(y-z) for a,y,z in zip(discrepancy,realized,wanted))>0:
            raise ValueError("the pricing step did not majorize the claimed target")
        words.append(x)
        for i,y in enumerate(realized):
            discrepancy[i] += y-wanted[i]
    return tuple(words),tuple(d/count for d in discrepancy)


def approach_feasible(response,inequalities,rounds):
    """Return product responses and componentwise violation for a coupled linear relaxation."""
    total = [F(0)]*inequalities
    actions = []
    for _ in range(rounds):
        penalties = [max(0,x) for x in total]
        action,payoff = response(penalties)
        if len(payoff)!=inequalities or any(abs(x)>1 for x in payoff):
            raise ValueError("each residual must be in the unit interval in absolute value")
        actions.append(action)
        for i,v in enumerate(payoff):
            total[i] += v
    return actions,tuple(v/rounds for v in total)


def trace(word,positions):
    return sum(((word>>i)&1) << j for j,i in enumerate(positions))


def best_compatible(pools,links,owned,target):
    """Exact min-sum on sampled bags. links[v]=(parent, parent positions, child positions)."""
    count = len(pools)
    if not count or len(links)!=count or links[0] is not None or len(owned)!=count:
        raise ValueError("expected a rooted tree and one owned-label list per bag")
    children = [[] for _ in pools]
    for v in range(1,count):
        parent,left,right = links[v]
        if not 0<=parent<v or len(left)!=len(right):
            raise ValueError("bag order must put parents first with aligned ports")
        children[parent].append((v,left))
    labels = sorted(j for occurrences in owned for _,j in occurrences)
    if labels!=list(range(len(target))):
        raise ValueError("ordinary labels must have one owner")
    dp = [{} for _ in pools]
    for v in reversed(range(count)):
        upward = () if v==0 else links[v][2]
        for word in set(pools[v]):
            value = sum((word>>i & 1)!=target[j] for i,j in owned[v])
            for child,positions in children[v]:
                choice = dp[child].get(trace(word,positions))
                if choice is None:
                    break
                value += choice[0]
            else:
                key = trace(word,upward)
                if key not in dp[v] or value<dp[v][key][0]:
                    dp[v][key] = value,word
    if 0 not in dp[0]:
        return None
    result = [0]*len(target)
    needed = [0]*count
    selected = []
    for v in range(count):
        word = dp[v][needed[v]][1]
        selected.append(word)
        for i,j in owned[v]:
            result[j] = word>>i & 1
        for child,positions in children[v]:
            needed[child] = trace(word,positions)
    if sum(x!=y for x,y in zip(result,target))!=dp[0][0][0]:
        raise ArithmeticError("the reconstructed ordinary cost differs from the optimum")
    return dp[0][0][0],tuple(result),tuple(selected)
