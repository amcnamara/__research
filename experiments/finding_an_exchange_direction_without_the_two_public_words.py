"""A separating parity by polynomial symmetries of a public proper formula.

No solutions, list of variables to inspect, or signs as side information.
The guarantee requires two words in all and enough certified directions,
one on each remaining leaf. On every other outcome use fair parity.
"""

from collections import Counter
from itertools import product

from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import (
    polynomial, shorten, simplify,
)


def graded(t):
    return len(t), t


def reduce_by(row, W):
    """Column elimination in the squarefree binary function space."""
    row = set(row)
    remainder = set()
    while row:
        t = max(row, key=graded)
        if t in W:
            row ^= W[t]
        else:
            row.remove(t)
            remainder.add(t)
    return remainder


def span(rows):
    W = {}
    for f in rows:
        r = reduce_by(f,W)
        if r:
            W[max(r,key=graded)] = r
    return W


def move(f, a):
    """Translation minus the input, for an integer mask on physical names."""
    result = set()
    for t in f:
        terms = {t}
        for v in t:
            if a>>(v-1)&1:
                terms |= {tuple(x for x in m if x!=v) for m in terms}
        terms.remove(t)
        result ^= terms
    return result


def directions(live, W, trace):
    """Compute the full subgroup taking W to W over the binary field."""
    G = [1<<(v-1) for v in sorted(live)]
    trace.append(len(G))
    for i in range(1,1+max(map(len,W), default=0)):
        seen = {}
        subgroup = []
        for a in G:
            # Linear on G, possibly nonlinear on the ambient cube.
            column = {(t,m) for t in W for m in reduce_by(move(W[t],a),W)
                      if len(m)>=len(t)-i}
            while column:
                top = max(column)
                if top not in seen:
                    seen[top] = (column,a)
                    break
                residual, d = seen[top]
                column ^= residual
                a ^= d
            else:
                subgroup.append(a)
        G = subgroup
        trace.append(len(G))
        if not G:
            break
    return G


def substitute(W, v, tail):
    """On the affine consequence v+tail=0, forget v in every basis row."""
    for f in W.values():
        g = set()
        for t in f:
            if v in t:
                s = set(t)-{v}
                for m in tail:
                    g ^= {tuple(sorted(s.union(m)))}
            else:
                g ^= {t}
        yield g


def quotient(live, W):
    """Triangular affine elimination. Record the pullback of each shift."""
    stack = []
    live = set(live)
    while () not in W:
        p = next((m for m in W if len(m)==1),None)
        if not p:
            break
        v, = p
        tail = W[p]-{p}
        stack.append((v,sum(1<<(m[0]-1) for m in tail if m)))
        W = span(substitute(W,v,tail))
        live.remove(v)
    return live,W,stack


def lift(a, stack):
    for v,mask in reversed(stack):
        a |= ((mask&a).bit_count()&1)<<(v-1)
    return a


def turn(live, rows, info):
    used = {abs(x) for c in rows for x in c}
    assert used<=live
    if free := live-used:
        info["free"] = len(free)
        return 1<<(min(free)-1)
    W = span(map(polynomial,sorted(rows)))
    live,W,stack = quotient(live,W)
    info["pivots"] = len(stack)
    if () in W:
        return None  # impossible
    info["dimension"] = len(W)
    if () not in W and not live:
        return 0  # no nonzero symmetry certified
    G = directions(live,W,info.setdefault("group",[]))
    info["support"] = (a := lift(G[0],stack) if G else 0).bit_count()
    return a


def simultaneous(targets):
    """Solve d.a=1 for all d in a nonempty set of candidate directions."""
    W = {}
    for d in sorted(targets):
        rhs = 1
        while d:
            v = d & -d
            if v not in W:
                W[v] = d,rhs
                break
            a,b = W[v]
            d ^= a
            rhs ^= b
        else:
            if rhs:
                return None
    out = 0
    for v in sorted(W,reverse=True):
        d,b = W[v]
        if b^(out&d).bit_count()&1:
            out |= v
    return out


def cover(targets):
    """Pair one row with at least half the remaining directions each time."""
    rest = set(targets)
    assert rest and 0 not in rest
    result = []
    while rest:
        # Assign columns in order, deciding rows at their last one.
        final = {}
        for d in rest:
            final.setdefault(d.bit_length()-1,[]).append(d)
        a = 0
        for j in sorted(final):
            if sum((a&d).bit_count()&1 for d in final[j])*2<len(final[j]):
                a |= 1<<j
        result.append(a)
        rest = {d for d in rest if (a&d).bit_count()%2==0}
    assert len(result)<=len(targets).bit_length()
    return result


def guesses(n, proposals, bits):
    """Unverified list. Orthogonality makes every wrong direction harmless."""
    D = sorted(set(proposals)-{0})
    if not D:
        return Cut(bits(n),(),0)
    e = bits((len(D)-1).bit_length()) if len(D)>1 else 0
    a = bits(n)
    if e<len(D) and (D[e]&a).bit_count()%2==0:
        a ^= D[e]&-D[e]
    return Cut(a,(),0)


def combine(n, targets, bits, info):
    if not targets or 0 in targets:
        info["choice"] = "guesses"
        return guesses(n,targets,bits)
    a = simultaneous(targets)
    if a is None:
        masks = cover(targets)
        k = len(masks)
        choice = bits(k)
        a = 0
        if choice:
            for j,m in enumerate(masks):
                if choice>>j&1:
                    a ^= m
        else:
            a = bits(n)
        info["choice"] = ("mixed",k)
    else:
        info["choice"] = "one"
    return Cut(a,(),0)


def candidates(n, source, info, *, depth=1):
    """Pin the most frequent recovered binary variables. Fixed log depth cap."""
    binary,triples = shorten(source)
    count = Counter(abs(x) for c in binary for x in c)
    schedule = sorted(count,key=lambda t:(-count[t],t))[:min(depth,n.bit_length())]
    info["schedule"] = schedule
    targets = set()
    for signs in product((1,-1),repeat=len(schedule)):
        pins = [a*b for a,b in zip(schedule,signs)]
        fixed,rows = simplify(binary | triples,pins)
        branch = {}
        info.setdefault("leaves",[]).append(branch)
        if fixed is None:
            branch["inconsistent"] = True
            continue
        live = set(range(1,n+1))-{abs(v) for v in fixed}
        branch["left"] = len(live)
        shift = turn(live,rows,branch)
        if shift is not None:
            branch["shift"] = shift
            targets.add(shift)
    return targets


def propose(n, rows, bits, info):
    assert all(len(c)==len(set(map(abs,c)))==3 and
               all(1<=abs(x)<=n for x in c) for c in rows)
    return combine(n,candidates(n,rows,info),bits,info)


def corrected(n, rows, bits, info, *, depth=2):
    """Fixed depth, at most depth + 2**depth addresses in the correction."""
    D = candidates(n,rows,info,depth=depth)
    if not D or 0 in D or simultaneous(D) is not None:
        return combine(n,D,bits,info)
    pins = [v-1 for v in info["schedule"]]
    chosen = [(d&-d).bit_length()-1 if (d:=b.get("shift")) else None
              for b in info["leaves"]]
    support = sorted(set(pins)|{v for v in chosen if v is not None})
    result = 0
    for m in range(1<<len(support)):
        j = 0
        for v in pins:
            j = 2*j + (1^(m>>support.index(v)&1))
        if chosen[j] is not None:
            result |= (m>>support.index(chosen[j])&1)<<m
    return Cut(0,tuple(support),result)
