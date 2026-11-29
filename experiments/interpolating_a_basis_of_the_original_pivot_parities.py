"""Basis syndromes, verified affine rounding and an aligned layered source with a cut bridge."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from random import Random

from exterior_pair_waves_before_pivot_repair import role_rows
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from signed_population_classes_on_robust_row_inputs import loss


def odd_target(row):
    return 1 ^ (sum(v<0 for v in row) % 2)


def insert(echelon, mask, rhs):
    while mask:
        j = mask.bit_length()-1
        if j not in echelon:
            echelon[j] = mask,rhs
            return True
        other, predicted = echelon[j]
        mask ^= other
        rhs ^= predicted
    return not rhs


def form_basis(rows, order=None):
    names = sorted({abs(v) for row in rows for v in row})
    index = {v:i for i,v in enumerate(names)}
    masks = [sum(1 << index[abs(v)] for v in row) for row in rows]
    order = tuple(range(len(rows)) if order is None else order)
    if sorted(order)!=list(range(len(rows))):
        raise ValueError("expected a permutation of row addresses")
    pivot = {}
    basis = []
    reps = [0]*len(rows)
    for e in order:
        m, used = masks[e], 0
        while m:
            i = m.bit_length()-1
            if i not in pivot:
                new = 1 << len(basis)
                pivot[i] = m, used ^ new
                basis.append(e)
                used = new
                break
            other,tag = pivot[i]
            m ^= other
            used ^= tag
        reps[e] = used
    return names,masks,basis,reps


def round_affine(rows,names,equations):
    """Walsh expansion of eight times the literal loss on the basis solution space."""
    echelon = {}
    if not all(insert(echelon,m,b) for m,b in equations):
        raise ValueError("inconsistent basis targets")
    forms = {}
    free = []
    for i,v in enumerate(names):
        if i not in echelon:
            forms[v] = 1 << i,0
            free.append(i)
            continue
        m,b = echelon[i]
        m ^= 1 << i
        out = 0
        while m:
            j = (m&-m).bit_length()-1
            prev,offset = forms[names[j]]
            out ^= prev
            b ^= offset
            m &= m-1
        forms[v] = out,b
    coeff = Counter()
    for row in rows:
        terms = [(0,1)]
        for lit in row:
            m,b = forms[abs(lit)]
            factor = (-1)**(b ^ (lit<0))
            terms += [(other^m,c*factor) for other,c in terms]
        for m,c in terms:
            coeff[m] += c
    mean = F(coeff[0],8)
    chosen = 0
    for i in free:
        mask = 1 << i
        bit = int(coeff[mask]>0)
        chosen |= bit << i
        rest = Counter()
        for m,c in coeff.items():
            rest[m & ~mask] += -c if bit and m&mask else c
        coeff = rest
    word = {v:b ^ ((chosen&m).bit_count()%2) for v,(m,b) in forms.items()}
    if loss(rows,word)>mean:
        raise ArithmeticError("affine word exceeds the exact initial mean")
    return word,mean


@dataclass
class BasisResult:
    basis: list
    loads: list
    odd_errors: int
    affine_mean: F
    word: dict
    failures: int


def basis_word(rows, designation=None, order=None):
    raw = tuple(tuple(row) for row in rows)
    groups = role_rows(raw,designation)
    ordered = tuple(row for group in groups.values() for row in group)
    names,masks,basis,reps = form_basis(raw,order)
    targets = tuple(map(odd_target,raw))
    label = sum(targets[e] << i for i,e in enumerate(basis))
    bad = [e for e,r in enumerate(reps) if (r&label).bit_count()%2 != targets[e]]
    loads = [0]*len(raw)
    base = set(basis)
    for e,r in enumerate(reps):
        if e not in base:
            loads[e] = 1
            while r:
                j = (r&-r).bit_length()-1
                loads[basis[j]] += 1
                r &= r-1
    equations = [(masks[e],targets[e]) for e in basis]
    word,mean = round_affine(raw,names,equations)
    word = optimal_word(ordered,word)
    return BasisResult(basis,loads,len(bad),mean,word,loss(raw,word))


def bridge_rows(side, degree, seed, k=30):
    """A bounded-degree macrograph with one designated tree bridge and fifteen noisy labels."""
    if not 1<=degree<=side or side<2 or k!=30:
        raise ValueError("expected a valid macrograph side, degree and thirty rows per pivot")
    tree = [(i,i+1) for i in range(side-1)]+[(side+i,side+i+1) for i in range(side-1)]
    bridge = (0,side)
    tree.append(bridge)
    cross = [(i,side+(i+j)%side) for i in range(side) for j in range(degree)]
    edges = tree+[e for e in cross if e!=bridge]
    rng = Random(seed)
    rows = []
    pivots = []
    basis = []
    on_tree = set(tree)
    dirty = set(range(1,16))
    for i,e in enumerate(edges):
        p = 2*k*side+i+1
        pivots.append(p)
        if e==bridge:
            negatives = dirty
        elif e in on_tree:
            negatives = set(rng.sample(range(k),k//2))
        else:
            a = rng.choice((7,8))
            negatives = set(rng.sample(sorted(dirty),a))
            negatives.update(rng.sample(sorted(set(range(k))-dirty),k//2-a))
        for j in range(k):
            if not j or e in on_tree:
                basis.append(len(rows))
            psign = int(j in negatives)
            noise = int(e==bridge and j in dirty)
            first = rng.randrange(2)
            second = 1 ^ noise ^ psign ^ first
            rows.append(((-1)**psign*p,(-1)**first*(1+k*e[0]+j),(-1)**second*(1+k*e[1]+j)))
    return rows,pivots,basis,edges
