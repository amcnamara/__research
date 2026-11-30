"""Evaluate an even parity on a circular interval chart, with uniform fixed-point error control."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd

from ordinary_odds_reads_on_noisy_replica_sat_measurements import LAST


def recover_circular_scopes(records, width=60):
    """Recover an actual cyclic order from unordered, renamed supports and their signed copies."""
    banks = defaultdict(list)
    for raw,sign in records:
        scope = frozenset(raw)
        if len(scope)!=width or sign not in (0,1):
            raise ValueError("each signed cyclic scope needs the prescribed distinct names")
        banks[scope].append(sign)
    scopes = list(banks)
    n = len(scopes)
    if n<=2*width or gcd(n,width)!=1 or n%2!=1 or width%2!=0:
        raise ValueError("the overlap decoder requires a coprime odd size greater than twice the even width")
    incidence = defaultdict(list)
    for i,scope in enumerate(scopes):
        for v in scope:
            incidence[v].append(i)
    if len(incidence)!=n or any(len(v)!=width for v in incidence.values()):
        raise ValueError("expected a complete circle of distinct interval supports")
    order,seen = [],set()
    current,previous = 0,None
    for _ in range(n):
        if current in seen:
            raise ValueError("the overlap cycle closed before using every distinct scope")
        seen.add(current)
        order.append(current)
        a,b = sorted(scopes[current])[:2]
        candidates = set(incidence[a]) | set(incidence[b])
        neighbors = sorted(j for j in candidates if j!=current and len(scopes[current]-scopes[j])==1)
        if len(neighbors)!=2 or (previous is not None and previous not in neighbors):
            raise ValueError("the proper overlap edges must form one cycle")
        onward = neighbors[0] if neighbors[0]!=previous else neighbors[1]
        previous,current = current,onward
    if current!=order[0]:
        raise ValueError("the final overlap did not close")
    names = []
    for i,j in zip(order,order[1:]+order[:1]):
        name, = scopes[i]-scopes[j]
        names.append(name)
    doubled = names+names[:width-1]
    if len(set(names))!=n or any(scopes[j]!=frozenset(doubled[i:i+width]) for i,j in enumerate(order)):
        raise ValueError("the recovered circular word must reproduce every received mask")
    return names,[banks[scopes[j]] for j in order]


def dual_rows(n,marks,width=60):
    """Solve t[j]+t[j-width]=c[j]+c[j-1], using the evenness of c on an odd circle."""
    marks = set(marks)
    if len(marks)%2 or width%2 or n%2!=1 or gcd(n,width)!=1 or not width<n:
        raise ValueError("expected an even terminal set and even window width on a coprime odd circle")
    if not marks<=set(range(n)):
        raise ValueError("the marked physical purpose needs valid original positions")
    selected = bytearray(n)
    i = 0
    for _ in range(n-1):
        other = (i+width)%n
        selected[other] = selected[i]^(other in marks)^((other-1)%n in marks)
        i = other
    return selected


def scaled_power(base, exponent, scale):
    power = (base.numerator*scale)//base.denominator
    result = scale
    while exponent:
        if exponent%2:
            result = result*power//scale
        power = power*power//scale
        exponent //= 2
    return result


def logical_meter(signs,marks,width=60,weight=LAST):
    n = len(signs)
    selected = dual_rows(n,marks,width)
    counts = [Counter(),Counter()]
    for side,bank in zip(selected,signs,strict=True):
        if len(bank) not in (1,2) or any(bit not in (0,1) for bit in bank):
            raise ValueError("each logical interval must occur once or twice with binary targets")
        net = len(bank)-2*sum(bank)
        counts[side][net] += 1
    scale = 1 << (101+n.bit_length())
    def product(table):
        if table[0]:
            return 0
        value = scale
        for strength in (1,2):
            w = weight**strength
            factor = (1-w)/(1+w)
            value = value*scaled_power(factor,table[strength]+table[-strength],scale)//scale
        if (table[-1]+table[-2])%2:
            value = -value
        return value
    u,v = map(product,counts)
    numerator = scale*(u+v)
    denominator = scale**2+u*v
    return F(denominator-numerator,2*denominator)
