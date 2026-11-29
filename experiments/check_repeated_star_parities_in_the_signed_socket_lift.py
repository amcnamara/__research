"""Check coefficient costs, disjoint signed switches and named quotient reconstruction."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE,connect_and_complement,log_bounds
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,insert,odd_target
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from repeated_star_parities_in_the_signed_socket_lift import (
    construct_printed,copy_kernel,disjoint_repairs,recover,sizing,
)
from shared_quantum_phases import homogeneous_kernel


def coefficient_checks():
    base = [(1,2,3,4),(-1,-2,-3,-4)]
    groups = sorted(x for s in base for x in s)
    tests = inequalities = strict = 0
    theta = [F(1,3),F(1,2),F(2,3),F(3,4)]
    for mask in range(1,16):
        counts = Counter()
        for order in product(range(2),repeat=8):
            assignment = {v:(i,1-i) for v,i in zip(groups,order)}
            lift = SocketLift(base,2,2,placements=assignment,by_sign=True)
            parities = [sum(bool(mask&(1<<(j//2))) and j%2 for j in (v-1 for v in star))%2
                        for star in lift.labels]
            if parities[0]==parities[1] and parities[2]==parities[3]:
                counts[parities[0],parities[2]] += 1
            tests += 1
        # For one selected clone in each active two-clone cloud, each of its
        # two signed groups has one selected position. Inactive groups have none.
        tilts = [theta[j] if mask&(1<<j) else 0 for j in range(4)]
        normal = 1
        for t in tilts:
            if t:
                normal *= (2*t)**2
        even = odd = 0
        for bits in product((0,1),repeat=4):
            weight = 1
            for b,t in zip(bits,tilts):
                if b:
                    weight *= t
            if sum(bits)%2:
                odd += weight
            else:
                even += weight
        assert odd<=even
        for h in product(range(2),repeat=2):
            exact = F(counts[h],256)
            coefficient = ((even,odd)[h[0]]*(even,odd)[h[1]])**2/normal
            assert exact<=coefficient
            inequalities += 1
            strict += exact<coefficient
    return tests,inequalities,strict


def repairs():
    base = [(1,2,3,4),(-1,-2,-3,-4)]
    completed = rejected = changed = widths = 0
    for copies,seed in ((384,0),(384,3),(1536,13),(1536,19),(3072,31)):
        lift = SocketLift(base,copies,4,rng=Random(seed),by_sign=True)
        old = [s.copy() for s in lift.labels]
        switches = disjoint_repairs(lift,4,500)
        if switches is None:
            assert lift.labels==old
            rejected += 1
            continue
        endpoints = set()
        altered = Counter()
        for a,b in switches:
            vertices = set(lift.edge(a)+lift.edge(b))
            assert len(vertices)==4 and vertices.isdisjoint(endpoints)
            endpoints.update(vertices)
        for i,(prev,now) in enumerate(zip(old,lift.labels)):
            for j,(x,y) in enumerate(zip(prev,now)):
                if x!=y:
                    assert x in lift.clouds[abs(base[i//copies][j])]
                    assert y in lift.clouds[abs(base[i//copies][j])]
                    altered[x] += 1
        assert all(k==1 for k in altered.values())
        assert not any(lift.on_short_cycle(port,4) for pool in lift.groups.values() for port in pool)
        completed += 1
        changed += len(switches)
        widths += len(lift.labels)
    assert completed and changed
    # A pair of identical placements makes a K(2,4) component with overlapping short cycles.
    overlap = SocketLift(base,2,2,placements={v:(0,1) for s in base for v in s},by_sign=True)
    assert disjoint_repairs(overlap,4,100) is None
    return completed,rejected,changed,widths


def constants():
    D = DEGREE
    # Bound log(D) and log(60) by short series at normalized mantissas.
    l2,u2 = log_bounds(F(2))
    top = D.bit_length()-1
    ld = top*u2+log_bounds(F(D,1<<top))[1]
    l60 = 5*u2+log_bounds(F(60,32))[1]
    mix = F(1,2000)
    dense = -F(D,60)+9+6*ld
    sparse = 7+4*ld+F(D,2)*(1+l60)
    constant = (1-mix)*dense+mix*sparse
    slope = (1-mix)*5+mix*(3-F(D,2))
    assert constant<-F(D,100) and slope<-10
    for m in (1,70,2**256):
        L,g,budget = sizing(m,60*m)
        assert L>=200*m and L%D==0 and 16*D*(2*D**(g+3))<L
        assert budget>0
    return float(constant),float(slope),3


def connectors():
    source = [tuple(range(1,61)),tuple(range(61,121))]
    paired = connect_and_complement(source,1,complete_connectors=True)
    bridge = paired[4:]
    names = sorted({abs(x) for star in bridge for x in star})
    bits = {v:1<<j for j,v in enumerate(names)}
    masks = [sum(bits[abs(v)] for v in star) for star in bridge]
    assert len(names)==62 and len(bridge)==2*31**2
    assert len(homogeneous_kernel(len(names),masks))==2
    left = {abs(v) for star in bridge for v in star[:30]}
    assert len(left)==31
    checked = 0
    for a,b in product(range(2),repeat=2):
        raw = {v:(a if v in left else b) for v in names}
        for star in bridge:
            for j,(x,y) in enumerate(zip(star[::2],star[1::2])):
                values = ((j>=15),raw[abs(x)]^(x<0),raw[abs(y)]^(y<0))
                assert sum(values)%2==1
                checked += 1
    # Placing every type identically gives noncoherent repeated parities.
    layout = SocketLift(source[:1]+[tuple(-x for x in source[0])],2,2,
                        placements={s*v:(0,1) for v in source[0] for s in (1,-1)},by_sign=True)
    masks = [sum(1<<(v-1) for v in star) for star in layout.labels]
    spurious = len(copy_kernel(masks,[(0,1),(2,3)],120))
    assert spurious==119
    return len(bridge),checked,spurious


def physical():
    rng = Random(12513)
    first = []
    for j in range(30):
        a,b = 2*j+1,2*j+2
        first.extend((a,-b if j<15 else b))
    second = first.copy()
    second[32] *= -1
    base = [first,[-v for v in first],second,[-v for v in second]]
    copies = 120
    lift = SocketLift(base,copies,120,rng=rng,by_sign=True)
    raw_rows = ordinary_rows(tuple(lift.materialize()))
    cloud = {v:i for i,group in lift.clouds.items() for v in group}
    pivot_names = [abs(raw_rows[j][0]) for j in range(0,len(raw_rows),30)]
    named_blocks = [tuple(pivot_names[j:j+copies]) for j in range(0,len(pivot_names),copies)]
    masks = [sum(1<<(v-1) for v in s) for s in lift.labels]
    blocks = [range(i,i+copies) for i in range(0,len(masks),copies)]
    basis = copy_kernel(masks,blocks,len(cloud))
    assert len(basis)==len(base[0])
    ordinary,names = transformed(raw_rows,rng)
    renamed_blocks = []
    for block in named_blocks:
        group = [abs(names[v]) for v in block]
        rng.shuffle(group)
        renamed_blocks.append(group)
    rng.shuffle(renamed_blocks)
    quotient = recover(ordinary,renamed_blocks)
    assert len(quotient.rows)==120 and quotient.repeats==120
    correspondence = defaultdict(set)
    for v,i in cloud.items():
        correspondence[i].add(quotient.coordinates[abs(names[v])][0])
    assert all(len(x)==1 for x in correspondence.values()) and len(set.union(*correspondence.values()))==60
    _,masks,_,_ = form_basis(ordinary)
    eq = {}
    assert not all(insert(eq,m,odd_target(row)) for m,row in zip(masks,ordinary))
    inconsistent = list(raw_rows)
    p,a,b = inconsistent[0]
    inconsistent[0] = (p,-a,b)
    try:
        recover(inconsistent,named_blocks)
    except ValueError as error:
        assert "signs" in str(error)
    else:
        raise AssertionError("accepted a contradictory signed base slot")
    scores = 0
    for _ in range(100):
        word = {abs(v):rng.randrange(2) for r in quotient.rows for v in r}
        assert literal_score(ordinary,quotient.lift_word(word))==copies*literal_score(quotient.rows,word)
        scores += len(ordinary)
    printed_scores = 0
    for decorated in (False,True):
        _,_,native = print_native(raw_rows,decorated)
        received,relabel = transformed([r for block in native for r in block],rng)
        del native
        groups = [[abs(relabel[v]) for v in block] for block in named_blocks]
        full = construct_printed(received,groups)
        assert full is not None and literal_score(received,full)==0
        assert set(full)=={abs(v) for r in received for v in r}
        printed_scores += len(received)
        del received,full
    return len(raw_rows),len(quotient.rows),len(basis),scores,printed_scores


if __name__=="__main__":
    print("Two entropy coefficients and size tests",constants())
    print("Uniform socket configurations and exact coefficient comparisons",coefficient_checks())
    print("Disjoint repairs, initial rejections, switches and stars",repairs())
    print("Connector stars, coherent row parities and deliberately spurious dimension",connectors())
    print("Received and compressed clauses, coherent dimension, word scores and named native scores",physical())
