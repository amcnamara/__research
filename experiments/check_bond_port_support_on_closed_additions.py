"""Compare normalized supports with explicit contractions and original named tree seeds."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from bond_port_support_on_closed_additions import BondPortRootLaw, PortSupport, combine
from bridge_blocks_for_quaternary_root_trials import BridgeBlockRootLaw, ComponentTreewidthRootLaw
from check_return_support_on_two_quaternary_cycles import signed_connection_rows
from check_root_support_on_mixed_quaternary_additions import conserved_rows
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from learning_quaternary_witness_codes import _native_lift
from eliminating_closed_quaternary_components import QuotientElimination
from sampling_closed_quaternary_additions import DIGITS, port_sign


def random_tensor(ports,rng):
    choices = tuple(permutations(DIGITS))
    frames = rng.choices(choices,k=len(ports))
    charge = Counter(rng.choices(DIGITS,k=rng.choice((1,2,3,5))))
    tab = {}
    for word in product(DIGITS,repeat=len(ports)):
        s = sum(p[x] for p,x in zip(frames,word))%4
        tab[word] = F(charge[s],charge.total())
    positive = {z:w for z,w in tab.items() if w}
    return tab, PortSupport(ports,frozenset(positive),min(positive.values()))


def direct_joins():
    rng = Random(55612)
    stats = Counter()
    for a,b,j in ((1,1,1),(1,1,2),(1,2,2),(2,1,3),(0,0,2),(0,1,2),(1,0,2)):
        first = tuple(range(a+j))
        second = tuple(range(a,a+j+b))
        for _ in range(16):
            ltab,left = random_tensor(first,rng)
            rtab,right = random_tensor(second,rng)
            result = combine(left,right)
            exact = {}
            for ext in product(DIGITS,repeat=a+b):
                value = sum(ltab[ext[:a]+mid]*rtab[mid+ext[a:]]
                            for mid in product(DIGITS,repeat=j))/4**(j-1)
                if value:
                    exact[ext] = value
                stats["atoms"] += 1
            assert result.words==exact.keys() and result.minimum<=min(exact.values(),default=0)
            for n,side in ((b,left),(a,right)):
                if n:
                    assert result.density >= side.density
                    if result.density==side.density:
                        assert result.minimum >= side.minimum
                        stats["inherited"] += 1
                    else:
                        stats["strict"] += 1
    return stats


def small_prints():
    rng = Random(999171)
    stats = Counter()
    for n,width in ((4,4),(6,6)):
        edges = cycle_matching(n)
        for sample in range(10):
            rows = (conserved_rows(edges,sample) if sample<4 else
                    make_rows(edges,{i for i in range(len(edges)) if rng.getrandbits(1)},rng,general=True))
            cert = BridgeBlockRootLaw(rows,width=width)
            law = cert.law
            hist = Counter()
            root = law.tables[law.graph.order[0]]
            for digits in product(DIGITS,repeat=len(law.chords)):
                values = law._finish(zip(law.chords,digits),law.graph.order,law.graph.pivot)
                residual = sum(port_sign(i)*frame[values[e]]
                               for i,(frame,e) in enumerate(zip(root.frames,root.ports)))%4
                hist[residual,] += 1
            assert cert.residual.words==hist.keys()
            assert (cert.lower>0)==((0,) in hist)
            assert cert.residual.minimum<=F(min(hist.values()),hist.total())
            stats["chord seeds"] += hist.total()
            if sample<4:
                grouped = BondPortRootLaw(rows,width=0)
                assert bool(grouped.lower)==bool(cert.lower)
                assert grouped.lower<=F(hist[0,],hist.total())
                stats["closed rigid tensors"] += 1
            if cert.lower:
                word = cert.bounded_draw(8,rng)
                assert word is not None and not loss(literal_masks(rows),word)
                stats["named"] += 1
                if n==4:
                    for decorated in (False,True):
                        anchor,_,blocks = print_native(rows,decorated)
                        full = _native_lift(blocks,rows,word,anchor,1,decorated)
                        masks = literal_masks(row for block in blocks for row in block)
                        assert not loss(masks,full)
                        stats["native rows"] += len(masks)
            else:
                assert cert.bounded_draw(8,rng) is None
                stats["infeasible"] += 1
    return stats


def tree_of_blocks(count):
    links = [(i,(i-1)//2) for i in range(1,count)]
    base = list(combinations(range(4),2))
    result, ends = [], {}
    fresh = 4*count
    for i in range(count):
        incident = [e for e,uv in enumerate(links) if i in uv]
        for j,(u,v) in enumerate(base):
            u,v = 4*i+u,4*i+v
            if j<len(incident):
                result.extend(((u,fresh),(fresh,v)))
                ends[i,incident[j]] = fresh
                fresh += 1
            else:
                result.append((u,v))
    result.extend((ends[u,e],ends[v,e]) for e,(u,v) in enumerate(links))
    return result


def branching_sources():
    rng = Random(808134)
    data = []
    for count in (3,7,15):
        edges = tree_of_blocks(count)
        rows = make_rows(edges,{i for i in range(len(edges)) if rng.randrange(3)},rng,general=True)
        cert = BridgeBlockRootLaw(rows,width=4)
        assert len(cert.messages)==count and cert.lower>0
        for _ in range(3):
            assert not loss(literal_masks(rows),cert.draw(rng))
        data.append((count,cert.law.n,len(rows),cert.width,cert.lower))
    return data


def cycle_of_rigid_pieces(count,rng):
    swap = (0,2,1,3)
    back = tuple(swap[-x%4] for x in DIGITS)
    negback = tuple(-y%4 for y in back)
    outer,frames = [],[]
    fresh = 4*count
    for k in range(count):
        for i,j in combinations(range(4),2):
            u,v = 4*k+i,4*k+j
            l,a,p,q,b,r = range(fresh,fresh+6)
            outer.extend(((u,l),(l,a),(a,p),(p,b),(a,q),(q,b),(b,r),(r,v)))
            frames.extend((swap,back,swap,back,swap,negback,swap,back))
            fresh += 6
        outer.append((4*k,4*((k+1)%count)+1))
        frames.append(swap)
    return signed_connection_rows(outer,frames,rng)


def stochastic_pieces():
    rng = Random(711374)
    result = []
    for count in (3,5):
        rows = cycle_of_rigid_pieces(count,rng)
        cert = BondPortRootLaw(rows,width=2)
        assert cert.width==2 and len(cert.factors)==count and cert.lower>0
        assert all(len(f.ports)==2 for f in cert.factors.values())
        for _ in range(3):
            assert not loss(literal_masks(rows),cert.draw(rng))
        exact = F(QuotientElimination(cert.law).count(),4**len(cert.law.chords))
        assert cert.lower<=exact<=1
        result.append((count,cert.law.n,len(rows),cert.lower,exact))
    return result


def high_degree_quotients():
    rng = Random(915512)
    results = []
    for n in (4,9,16):
        edges = []
        frames = []
        for u,v in product(range(3),range(3,3+n)):
            middle = 3+n+len(edges)//2
            edges.extend(((u,middle),(middle,v)))
            frames.extend(((0,2,1,3),rng.choice(((0,2,1,3),(1,0,2,3)))))
        rows = signed_connection_rows(edges,frames,rng)
        cert = ComponentTreewidthRootLaw(rows,width=3)
        law = cert.law
        assert len(law.roots)==3+4*n and cert.lower>0
        independent = QuotientElimination(law)
        assert independent.width==3 and independent.count()==cert.lower*4**len(law.chords)
        assert not loss(literal_masks(rows),cert.draw(rng))
        results.append((n,len(law.roots),len(rows),cert.width,cert.lower))
    return results


if __name__=="__main__":
    print("Exact contractions:",direct_joins(),flush=True)
    print("Printed seed and native controls:",small_prints(),flush=True)
    print("K4 block trees, packets, rows, open widths and floors:",branching_sources(),flush=True)
    print("Rigid component cycles, packets, rows and floors:",stochastic_pieces())
    print("Subdivided K3,n, components, rows, separator widths and probabilities:",high_degree_quotients())
