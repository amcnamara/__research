"""Certify coherence of repeated star syndromes and recover a signed quotient from pivot blocks."""

from collections import defaultdict,deque
from dataclasses import dataclass
from itertools import product
from math import isqrt

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    BASE_ERROR,DEGREE,PRE_JOIN_FRACTION,REPAIR,balanced_fallback,conditioned_rate,
    connect_and_complement,
)
from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from hidden_even_exterior_marks_on_expanding_pivots import star_matrix
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift,ball
from shared_quantum_phases import homogeneous_kernel
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from subcube_fiber_inverse import echelon


def disjoint_repairs(lift,girth_cutoff,vertex_budget,*,separated=False):
    """Remove short cycles using signed switches touching each vertex at most once."""
    bad = defaultdict(set)
    addresses = {}
    for ports in lift.groups.values():
        for port in ports:
            if lift.on_short_cycle(port,girth_cutoff):
                a,x = lift.edge(port)
                bad[a].add(x)
                bad[x].add(a)
                addresses[a,x] = port
    if len(bad)>vertex_budget or any(len(ns)!=2 for ns in bad.values()):
        return None
    selected = []
    seen = set()
    reserved = set()
    for a,x in addresses:
        if a in seen:
            continue
        component = ball(bad,[a],len(bad))
        if len(component)>girth_cutoff:
            return None
        if separated:
            nearby = ball(lift.graph,component,girth_cutoff)
            if any(v in bad and v not in component for v in nearby):
                return None
            reserved.update(nearby)
        seen.update(component)
        selected.append(addresses[a,x])
    used = set(bad)
    result = []
    for port in selected:
        i,j = port
        key = lift.base[i//lift.copies][j]
        pool = lift.groups[key if lift.by_sign else abs(key)]
        blocked = reserved if separated else used.union(ball(lift.graph,lift.edge(port),girth_cutoff))
        other = next((p for p in pool if all(v not in blocked for v in lift.edge(p))),None)
        if other is None:
            return None
        if separated:
            # Select all partners in the original graph before changing any edge.
            reserved.update(ball(lift.graph,lift.edge(other),girth_cutoff))
        else:
            used.update(lift.edge(other))
            lift.swap(port,other)
        result.append((port,other))
    if separated:
        for first,second in result:
            lift.swap(first,second)
    return result


def copy_differences(masks, blocks):
    return (masks[v] ^ masks[block[0]] for block in blocks for v in block[1:])


def copy_kernel(masks,blocks,width):
    return homogeneous_kernel(width, copy_differences(masks, blocks))


def independent_cloud_signatures(width, differences):
    """Read systematic nullspace columns directly, rejecting a coordinate that is not a free bit."""
    pivots = echelon(differences)
    signatures = []
    free_count = 0
    for i in range(width):
        if i not in pivots:
            signature = 1 << free_count
            free_count += 1
        else:
            lower = pivots[i] ^ (1 << i)
            signature = 0
            while lower:
                bit = lower & -lower
                signature ^= signatures[bit.bit_length() - 1]
                lower ^= bit
            # The free columns already supply every unit vector, including those encountered later.
            if signature.bit_count() != 1:
                raise ValueError("the repeated-syndrome space does not freely label its clouds")
        signatures.append(signature)
    return signatures


def sizing(base_count,groups,degree=DEGREE,*,separated=False,replication_power=4):
    if base_count<1 or groups<1 or degree!=DEGREE:
        raise ValueError("expected the registered regular reduction and a nonempty base")
    price = conditioned_rate(degree,PRE_JOIN_FRACTION)[0]
    delta = max(degree,60)
    if type(replication_power) is not int or replication_power<4:
        raise ValueError("a fixed replication power of at least four is required")
    minimum = max(2**16*degree,(base_count+1)**replication_power)
    if separated:
        minimum = max(minimum,(100*delta)**4096)
    copies = degree*((minimum+degree-1)//degree)
    while True:
        g = 4
        while delta**(16*(g+1))<=copies:
            g += 1
        total = base_count*copies
        explore = 2*delta**(g+3)
        budget = min(int(REPAIR*total),copies//(16*delta))
        overlap_explore = explore
        if separated:
            overlap_explore = 2*delta**(2*g+3)
            budget = min(budget,copies//(32*delta**(g+3)))
        nmin = copies//degree
        # L >= 2A bounds the per-exposure collision probability by 2 Delta A/L.
        if (copies>=200*base_count and 16*delta*explore<copies
                and 512*base_count*delta*explore**2<=budget
                and 1024*base_count*delta**2*overlap_explore**4<copies
                and nmin**4>=512*groups and isqrt(nmin)>=4*nmin.bit_length()
                and price*total>=6+groups*(60*total+1).bit_length()):
            return copies,g,budget
        copies *= 2


def regularized_rows(stars,rng=None,*,separated=False,replication_power=4):
    """A checked disjoint-repair variant of the one-sided full SAT reduction."""
    base = connect_and_complement(stars,2*31**2*BASE_ERROR.denominator,complete_connectors=True)
    groups = len({v for s in base for v in s})
    copies,g,budget = sizing(len(base),groups,separated=separated,replication_power=replication_power)
    try:
        lift = SocketLift(base,copies,DEGREE,rng=rng,by_sign=True)
    except TimeoutError:
        return balanced_fallback(DEGREE)
    if disjoint_repairs(lift,g,budget,separated=separated) is None:
        return balanced_fallback(DEGREE)
    width = sum(len(c) for c in lift.clouds.values())
    masks = [sum(1<<(v-1) for v in star) for star in lift.labels]
    blocks = [range(i,i+copies) for i in range(0,len(masks),copies)]
    if len(copy_kernel(masks,blocks,width))!=len(lift.clouds):
        return balanced_fallback(DEGREE)
    if len(ball(lift.graph,[-1],len(lift.graph)))!=len(lift.graph):
        return balanced_fallback(DEGREE)
    return iter(ordinary_rows(tuple(lift.materialize())))


@dataclass
class Quotient:
    rows: tuple
    coordinates: dict
    repeats: int

    def lift_word(self,word):
        return {v:word[t]^phase for v,(t,phase) in self.coordinates.items()}


def recover(rows,pivot_blocks, *, designated_pivots=None):
    """Recover signed clouds, validating either numbered pivot roles or the anonymous shore."""
    grouped = role_rows(rows, designated_pivots)
    blocks = tuple(tuple(block) for block in pivot_blocks)
    members = [v for block in blocks for v in block]
    if (not blocks or not blocks[0] or len({len(b) for b in blocks})!=1
            or len(set(members))!=len(members) or set(members)!=set(grouped)):
        raise ValueError("expected an equal-size partition of the received pivots")
    def support(pivot):
        return frozenset(abs(v) for _, a, b in grouped[pivot] for v in (a, b))

    same_support = True
    for block in blocks:
        if len(block) > 1:
            first = support(block[0])
            if any(support(v) != first for v in block[1:]):
                same_support = False
                break
    if same_support:
        # The difference space is zero. Its unit columns give singleton clouds in name order.
        names = sorted({abs(v) for group in grouped.values() for _, a, b in group for v in (a, b)})
        types = {name: i for i, name in enumerate(names, 1)}
        cloud_count = len(names)
    else:
        names, masks = star_matrix(grouped)
        signatures = independent_cloud_signatures(len(names), copy_differences(masks, blocks))
        clouds = {}
        types = {}
        for name, signature in zip(names, signatures, strict=True):
            types[name] = clouds.setdefault(signature, len(clouds)+1)
        cloud_count = len(clouds)
    signs = {}
    neighbors = defaultdict(list)
    prototypes = []
    for i,block in enumerate(blocks):
        base_pivot = cloud_count+1+i
        expected = None
        for pivot in block:
            types[pivot] = base_pivot
            pairs = set()
            touched = set()
            for p,a,b in grouped[pivot]:
                a_type,b_type = types[abs(a)],types[abs(b)]
                if a_type in touched or b_type in touched or a_type==b_type:
                    raise ValueError("a recovered star repeats an exterior type")
                touched.update((a_type,b_type))
                pair = tuple(sorted((a_type,b_type)))
                pairs.add(pair)
                keys = ((base_pivot,*pair),(base_pivot,a_type),(base_pivot,b_type))
                for key,lit in zip(keys,(p,a,b)):
                    first = signs.setdefault(key,lit)
                    v,w = abs(first),abs(lit)
                    flip = (first<0)^(lit<0)
                    if v == w:
                        if flip:
                            raise ValueError("observed literal signs have no coherent quotient")
                        continue
                    neighbors[v].append((w,flip))
                    neighbors[w].append((v,flip))
            if expected is not None and pairs!=expected:
                raise ValueError("the recovered pairings disagree inside a pivot block")
            expected = pairs
        prototypes.extend((base_pivot,a,b) for a,b in sorted(expected))
    phases = {}
    for root in types:
        if root in phases:
            continue
        phases[root] = 0
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for w,flip in neighbors.get(v, ()):
                value = phases[v]^flip
                if w in phases and phases[w]!=value:
                    raise ValueError("observed literal signs have no coherent quotient")
                if w not in phases:
                    phases[w] = value
                    queue.append(w)
    def signed(name,key):
        lit = signs[key]
        return -name if (lit<0)^phases[abs(lit)] else name
    quotient = tuple((signed(p,(p,a,b)),signed(a,(p,a)),signed(b,(p,b)))
                     for p,a,b in prototypes)
    return Quotient(quotient,{v:(types[v],phases[v]) for v in types},len(blocks[0]))


def perfect_quotient_word(quotient,size,budget_power=1):
    if not isinstance(budget_power,int) or budget_power<0:
        raise ValueError("expected an integer enumeration exponent")
    rows = quotient.rows
    pivots = sorted({abs(p) for p,_,_ in rows})
    exterior = sorted({abs(v) for _,a,b in rows for v in (a,b)})
    if 1<<len(pivots)>2*size**budget_power:
        return None
    for vector in product((0,1),repeat=len(pivots)):
        pword = dict(zip(pivots,vector))
        active = [(a,b) for p,a,b in rows if pword[abs(p)]==(p<0)]
        word = named_two_sat(exterior,active)
        if word is not None:
            return pword|word
    return None


def construct_printed(printed,pivot_blocks,budget_power=1):
    source,decorated,mapping = recover_printed_junctions(printed)
    quotient = recover(source,pivot_blocks)
    word = perfect_quotient_word(quotient,len(source),budget_power)
    if word is None:
        return None
    raw = quotient.lift_word(word)
    if loss(source,raw):
        raise ArithmeticError("quotient backtrace did not satisfy the received source")
    return _physical_word(printed,source,decorated,mapping,raw,0)
