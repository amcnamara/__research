"""One local correction at a reset. No SAT assignments enter the reader."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from a_common_parity_for_public_clause_resets import Indexed, prepare
from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from adding_a_local_correction_to_a_public_parity import Cut, read_cut
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok
from testing_public_exchange_directions_after_hidden_gates import unique


def paired(pins, h):
    """Yield (mass, preceding coordinates, chosen signed block)."""
    assert h > 0
    for i in range(0,len(pins),h):
        yield 1 << (i//h), tuple(abs(v)-1 for v in pins[:i]), pins[i:i+h]


def corrected(plan, h, ticket, linear):
    """Use one ticket in a padded power-of-two range and n fair bits."""
    for pins,_ in plan.steps:
        for weight, earlier, block in paired(pins,h):
            if ticket < weight:
                # Discard every linear coefficient on the selected trigger
                # vector except those on earlier blocks.
                omit = sum(1 << (abs(v)-1) for v in pins if abs(v)-1 not in earlier)
                a = sum((v > 0) << i for i,v in enumerate(block))
                phi = ((1 << (1<<len(block)))-1) ^ (1 << a)
                return Cut(linear & ~omit, tuple(abs(v)-1 for v in block), phi)
            ticket -= weight
    return Cut(linear,(),0)


def weight(plan,h):
    return sum(w for pins,_ in plan.steps for w,*_ in paired(pins,h))


def choose(plan,h,bits):
    count = weight(plan,h)
    ticket = bits((count-1).bit_length()) if count else 0
    return corrected(plan,h,ticket,bits(plan.n))


def make(g, d, copies):
    """Each variable in group i can rise only if its own condition holds.
    A single rise demands all the available positions of that group.
    """
    n = 8*(1+copies)
    payload = unique()
    rows = payload.copy()
    for i in range(copies):
        value = d if i==g else 0
        tags = range(9+8*i,17+8*i)
        for j,t in enumerate(tags):
            target = j+1 if ((85^value)>>j)&1==0 else -(j+1)
            rows.extend(ternary((-t,target),n))
            for other in tags:
                if other != t:
                    rows.append((-other,-target,t))
        # Evaluate every version of the 8-bit group independently, with
        # the unique old solution. No other group shares a new variable.
        alive = [w for w in range(256) if all(
                 (not w>>j&1 or value>>j&1) and
                 (not w or not value>>j&1 or w>>j&1) for j in range(8))]
        assert alive == ([0,value] if value else [0])
    W = [85, 85 | (d<<(8+8*g))]
    assert all(ok(rows,w) for w in W)
    return n,rows,W


def public(n, rows):
    """Propose one side of each binary, then certify each component."""
    p = prepare(n,rows,8)
    counts = Counter(abs(v) for c in p.clauses for v in c)
    signs = {}
    for c in p.clauses:
        if len(c)==2:
            v = min(c, key=lambda u:(counts[abs(u)],abs(u)))
            signs[abs(v)] = v
    adj = defaultdict(set)
    for c in p.clauses:
        for a,b in combinations((abs(v) for v in c if abs(v) in signs),2):
            adj[a].add(b)
            adj[b].add(a)
    left = set(signs)
    groups=[]
    while left:
        layer = {min(left)}
        found = set()
        while layer:
            found |= layer
            layer = {y for x in layer for y in adj[x]}-found
        left -= found
        if len(found) <= p.k:
            groups.append(tuple(signs[v] for v in sorted(found)))
    p.batch(Indexed(p.clauses),groups)
    return p


def spectrum(p,w,h):
    """Integrate fair linear coefficients by pairing one relevant bit.
    For each ticket calls the actual cut, including its table offset.
    """
    a,b = w
    d = a^b
    assert d
    hits=[]
    count = weight(p,h)
    for t in range(1<<(count-1).bit_length()):
        all_on = (1<<p.n)-1
        test = corrected(p,h,t,all_on)
        assert len(test.nonlinear)<=h
        bit = d & test.linear
        base = corrected(p,h,t,0)
        flip = corrected(p,h,t,bit&-bit)
        hits.append((base(a)^base(b))+(flip(a)^flip(b)))
    exact = Q(sum(hits[:count]),2*count)
    padded = Q(sum(hits),2*len(hits))
    assert exact==Q(count+1,2*count)
    assert padded==Q(len(hits)+1,2*len(hits))
    return exact,padded


def check():
    rng = Random(670)
    for copies in (1,3):
        tallies = Counter()
        for i in range(copies):
            for d in range(1,256):
                n,rows,W = make(i,d,copies)
                col,F=rename(n,rows,rng)
                w=[relabel(x,col) for x in W]
                assert all(ok(F,u) for u in w)
                p = public(n,F)
                assert len(p.steps)==copies and len(p.live)==8
                tallies[spectrum(p,w,2)] += 1
                if d==1:
                    for t in range(15):
                        cut = corrected(p,2,t,rng.getrandbits(n))
                        recovered = read_cut(cut,n,2)
                        assert all(cut(u)==recovered(u) for u in
                                   w+[rng.getrandbits(n) for _ in range(32)])
        print("signed",n,len(F),copies,tallies,flush=True)


def optimum():
    """Exact signed sums in Z[sqrt(2)] for k=8,h=2, including zero.
    Weight per deviation of size t is (sqrt(2)-1)^t.
    """
    def nonneg(a,b):
        if b<0:
            return a>=0 and a*a>=2*b*b
        return a>=0 or 2*b*b>=a*a
    weights=[(1,0)]
    for i in range(8):
        a,b=weights[-1]
        weights.append((2*b-a,a-b))
    masks=[sum(1<<i for i in range(256) if i.bit_count()==j) for j in range(9)]
    signs=[sum(1<<x for x in range(256) if (x&a).bit_count()&1) for a in range(256)]
    assert all((sum(u * t.bit_count() for t,u in zip(masks,v)))==m
               for v,m in zip(zip(*weights),(16,0)))
    total=zero=0
    for i,j in combinations(range(8),2):
        for table in range(16):
            vals=sum(1<<x for x in range(256)
                     if (table^(table>>((x>>i&1)+2*(x>>j&1))))&1)
            for raw in signs:
                ones=raw^vals
                assert not ones&1
                counts=[m.bit_count()-2*(m&ones).bit_count() for m in masks]
                a,b=(sum(q*r for q,r in zip(counts,v)) for v in zip(*weights))
                assert nonneg(a,b)
                total+=1
                zero+=int(a==b==0)
    print("weighted cuts", total, "equality",zero)


if __name__=="__main__":
    optimum()
    check()
