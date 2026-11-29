"""Construct genuine balanced wide rank witnesses and decode the companion signing after hiding names."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial,log
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,infer,verify
from reading_a_shore_word_from_identical_pauli_parities import printed_shore_word,shore_word
from rounding_linear_assignments_on_signed_literals import echelon
from rounding_named_pauli_clause_measurements import multiply,ordinary_loss,symplectic


def width_core(k):
    """Cross-coordinate commutations and one magic square involving every coordinate."""
    if k<2:
        raise ValueError("need at least two qubits")
    coord = [(1<<(k+i),1<<i) for i in range(k)]
    targets = set()
    active = {0,*(v for pair in coord for v in pair)}
    partners = {(i,i+1) for i in range(0,k-1,2)}
    if k%2:
        partners.add((k-2,k-1))
    for i,j in combinations(range(k),2):
        x,z = coord[i]
        y,w = coord[j]
        targets.update(product((x,z),(y,w)))
        if (i,j) in partners:
            square = [(x^y,z^w),(x^w,z^y)]
            targets.update(square)
            active.update(v for pair in square for v in pair)
    targets.update((0,a) for a in active)
    targets.update((a,0) for a in active)
    names = {}
    operators = {}

    def site(shore,axis,index):
        key = shore,axis,index
        if key not in names:
            names[key] = len(names)+1
            operators[names[key]] = (axis,0)
        return names[key]

    stars = []
    for a,b in sorted(targets):
        assert not symplectic(a,b,k)
        q = a^b
        edges = [(site(0,a,0),site(1,b,0),multiply(a,b,k)//2)]
        edges.extend((site(0,0,i),site(1,q,i),0) for i in range(1,30))
        stars.append((q,edges))
    for shift in ([*range(1,29),0,29],[*range(28),29,28]):
        edges = [(site(0,0,i),site(1,0,j),0) for i,j in enumerate(shift)]
        stars.append((0,edges))
    return stars,operators


def sign_twins(stars,operators,seed):
    rng = Random(seed)
    operators = dict(operators)
    full = []
    planted = []
    for q,edges in stars:
        assert len(edges)==30 and len({v for a,b,_ in edges for v in (a,b)})==60
        signs = [rng.randrange(2) for _ in edges]
        for reverse,pivot_bit in product((0,1),repeat=2):
            p = max(operators)+1
            operators[p] = (q,0)
            for i,(a,b,k) in enumerate(edges):
                sigma = int(i>=15)
                left = signs[i]^reverse
                planted_left = 1^sigma^pivot_bit
                pivot = (-1)**sigma*p
                full.append((pivot,(-1)**left*a,(-1)**(1^sigma^left^k)*b))
                planted.append((pivot,(-1)**planted_left*a,(-1)**(1^sigma^planted_left^k)*b))
    return full,planted,operators


def check_twins(reference,positive):
    pools = defaultdict(Counter)
    assert full_literal_parities(reference)==full_literal_parities(positive)
    for row,other in zip(reference,positive):
        assert row[0]==other[0]
        for x,y in zip(row[1:],other[1:]):
            assert abs(x)==abs(y)
            pools[abs(x)][x<0,y<0] += 1
    assert all(len(group)==4 and len(set(group.values()))==1 for group in pools.values())
    return pools


def sparse_word_checks(k,hidden=False,inference=False):
    reference,positive,table = sign_twins(*width_core(k),seed=958+k)
    pools = check_twins(reference,positive)
    assert verify(reference,full_literal_parities(reference),k,table)
    assert verify(positive,full_literal_parities(positive),k,table)
    measured,_ = transformed(positive,Random(370+k))
    word = shore_word(measured)
    assert word is not None and ordinary_loss(measured,word)==0
    recovered = None
    if inference:
        # Twin pivots have exactly the same rows in the full-parity group. Lift one inferred
        # pivot per quartet to all four and verify every equation on both signings.
        single = [row for i,row in enumerate(reference) if i//30%4==0]
        recovered,ops = infer(single)
        for i,row in enumerate(reference):
            ops[abs(row[0])] = ops[abs(reference[i//120*120][0])]
        assert recovered>=k and verify(reference,full_literal_parities(reference),recovered,ops)
        assert verify(positive,full_literal_parities(positive),recovered,ops)
    native = []
    if hidden:
        for decor in (False,True):
            _,_,blocks = print_native(positive,decor)
            signed,_ = transformed([row for block in blocks for row in block],Random(614+decor))
            del blocks
            physical = printed_shore_word(signed)
            assert physical is not None and ordinary_loss(signed,physical)==0
            native.append(len(signed))
            del signed,physical
    return k,len(reference),len(pools),recovered,native


def four_pool_comparison():
    rng = Random(1271)
    n = 30
    operators = {i+1:(0,0) for i in range(2*n)}
    templates = [(0,[(a+1,n+(a+h)%n+1,0) for a in range(n)]) for h in range(3)]
    base,positive,_ = sign_twins(templates,operators,seed=67)
    pools = check_twins(base,positive)
    degree = copies = 120
    slots = {}
    ext_count = 0
    for v,groups in pools.items():
        count = sum(groups.values())*copies//degree
        clones = range(ext_count+1,ext_count+count+1)
        ext_count += count
        for signs,size in groups.items():
            bag = list(clones)*(degree//4)
            assert len(bag)==size*copies
            rng.shuffle(bag)
            slots[v,signs] = bag
    received = [[],[]]
    repeated = []
    for i in range(0,len(base),n):
        sums = []
        for _ in range(copies):
            pivot = ext_count+len(received[0])//n+1
            row_sum = 0
            for src,other in zip(base[i:i+n],positive[i:i+n]):
                x,y = [],[]
                for a,b in zip(src[1:],other[1:]):
                    v = slots[abs(a),(a<0,b<0)].pop()
                    row_sum ^= 1<<(v-1)
                    x.append((-1 if a<0 else 1)*v)
                    y.append((-1 if b<0 else 1)*v)
                p = (-1 if src[0]<0 else 1)*pivot
                received[0].append((p,*x))
                received[1].append((p,*y))
            sums.append(row_sum)
        repeated.extend(row^sums[0] for row in sums[1:])
    assert all(not bag for bag in slots.values())
    groups = check_twins(*received)
    assert {tuple(sorted(g.values())) for g in groups.values()}=={(30,)*4}
    rank = len(echelon(repeated))
    assert ext_count-rank==len(pools)
    word = shore_word(received[1])
    assert word is not None and ordinary_loss(received[1],word)==0
    return len(received[0]),ext_count,rank,len(pools)


def four_group_cost():
    d = 3571320
    # Coarse integer log upper bounds suffice for both coefficient signs.
    assert 16>log(d) and 5>log(60)
    root = F(1999,2000)*(-F(d,60)+17+12*16)+F(13+8*16+(1+5)*d//2,2000)
    slope = F(1999*9+5-d//2,2000)
    assert root < -F(d,100) and slope < -10
    # Compare one-pool exchange-ball counting to literal scheduled permutations.
    from itertools import permutations
    checks = 0
    for n in range(2,8):
        for picked in range(1,n):
            ball = {frozenset(p[:picked]) for p in permutations(range(n))
                    if sum(p[i]>=picked for i in range(picked))<=1}
            assert len(ball)==1+picked*(n-picked)
            checks += factorial(n)
    return float(root),float(slope),checks


if __name__=="__main__":
    print("Four-pool entropy coefficients and literal exchange permutations",four_group_cost())
    print("Four-pool received rows, physical sites, difference rank and base sites",four_pool_comparison())
    for k in (2,6,9):
        print("Width, paired rows, exterior sites, recovered width and hidden counts",
              sparse_word_checks(k,hidden=(k==6),inference=(k in (2,6))),flush=True)
