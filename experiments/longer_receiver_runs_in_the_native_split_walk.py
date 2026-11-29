"""Reserve consecutive receiver slots as a lower comparison for the native split walk."""

from collections import Counter
from fractions import Fraction as F
from functools import cache

from receiver_cycles_in_the_native_split_walk import core_laws, uniform_losses
from split_core_transmission_first_visits import fiber_kernel
from two_incoming_sources_on_the_split_expander import SCALE, poisson_weights, stochastic_step


def shield_moves(w,length,cap,outlet,anchor):
    """Yield (new donor mask, new consecutive length, integer rate) for one recipient."""
    if length == 0:
        if w & (1<<outlet):
            yield w^(1<<outlet),0,1
            if cap:
                yield w,1,2
        return
    if length < 7:
        yield w,length-1,1
    if length < cap:
        yield w,length+1,1
    for j in range(1,length):
        if (anchor+j)%7 <= 2:
            yield w,j,1


@cache
def arm_rows(lane,caps,rate):
    """Index by six donor bits, then first and second receiver lengths."""
    neutral = fiber_kernel(6,(),())
    stride = (64,64*(caps[0]+1))
    rows = []
    for second in range(caps[1]+1):
        for first in range(caps[0]+1):
            for w in range(64):
                i = (second*(caps[0]+1)+first)*64+w
                moves = Counter({i-w+j:k for j,k in neutral[w].items()})
                for side,length in enumerate((first,second)):
                    for v,new,k in shield_moves(w,length,caps[side],4+side,3+lane+2*side):
                        moves[i+v-w+(new-length)*stride[side]] += k
                hold = rate-sum(moves.values())
                if hold < 0:
                    raise ArithmeticError("uniformization rate too small for the retained clocks")
                if hold:
                    moves[i] += hold
                rows.append(tuple(moves.items()))
    return rows


def all_site_laws(deadline,grid):
    rows = arm_rows(1,(1,4),16)
    transpose = [[] for _ in rows]
    for i,row in enumerate(rows):
        for j,weight in row:
            transpose[j].append((i,weight))
    weights = poisson_weights(grid)
    values = [0]*len(rows)
    values[50] = SCALE
    for ordinary in core_laws(deadline,grid):
        yield ordinary,values
        values = stochastic_step(values,transpose,weights)


def packet_groups(values):
    """First shield is binary on both all-site chains. Second shield is a length."""
    empty = [values[i] for i in range(0,len(values),64)]
    return (sum(empty[::2]),sum(empty[:2]),empty[0],sum(values[1:16]),sum(values[256:]))


def curve(deadline=49,grid=128):
    """Continuous lower bounds including the two original P-to-Q sources of every digon."""
    laws = all_site_laws(deadline,grid)
    previous = next(laws)
    interpolation = F(64,9*grid*grid)
    for i,current in enumerate(laws):
        if i >= 44*grid:
            lower,upper = [],[]
            for a,b in zip(previous,current):
                ap,bp = packet_groups(a),packet_groups(b)
                lower.append([max(0,F(min(x,y),SCALE)-interpolation) for x,y in zip(ap,bp)])
                missing_a,missing_b = SCALE-sum(a),SCALE-sum(b)
                upper.append([min(1,F(max(x+missing_a,y+missing_b),SCALE)+interpolation)
                              for x,y in zip(ap,bp)])
            l,r,empty = [upper[0][j]*upper[1][j] for j in range(3)]
            weak = upper[0][2]*upper[1][3]+upper[0][3]*upper[1][2]
            pin = lower[1][4]
            empty_low = lower[0][2]*lower[1][2]
            bonus = empty_low**2*pin*(2-pin)/2
            digon = uniform_losses(l,r,empty,weak,2)+bonus
            long_cycle = min(uniform_losses(l,r,empty,weak,n) for n in (3,None))
            a,b,c,h = lower[0][:4]
            ordinary_high = max(uniform_losses(a*a,b*b,c*c,2*c*h,n) for n in (2,None))
            yield F(i,grid),digon,long_cycle,bonus,ordinary_high
        previous = current


def protected_pin_bonus(k,arcs,cycles,masked,marked_pins):
    """Return distinct (donor, recipient Q, receiving digon) certificates."""
    first = {q:p for p,q in arcs[:k]}
    witnesses = []
    for cycle in cycles:
        if len(cycle)==2 and not any(masked[q][0] or masked[q][1] for q in cycle):
            q = next((v for v in cycle if first[v] in marked_pins),None)
            if q is not None:
                witnesses.append((first[q],q,cycle))
    return witnesses


def donor_lifetime():
    rows = arm_rows(0,(7,7),24)
    top = len(rows)-1
    seen = {top}
    stack = [top]
    while stack:
        for j,k in rows[stack.pop()]:
            if k and j%64 and j not in seen:
                seen.add(j)
                stack.append(j)
    states = sorted(seen)
    index = {s:i for i,s in enumerate(states)}
    rate = [[(index[j],c) for j,c in rows[s] if j in seen] for s in states]
    v = [1<<64]*len(rate)
    for _ in range(6200):
        w = [sum(c*v[j] for j,c in row) for row in rate]
        top = max(w)
        v = [(x<<64)//top for x in w]
    ratio = [F(sum(c*v[j] for j,c in row),x) for x,row in zip(v,rate)]
    return len(states),3/(24-min(ratio)),3/(24-max(ratio))
