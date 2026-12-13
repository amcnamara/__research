"""Public zero-first elimination and contractions of a legal selection tensor.

The input to the cell reader is literal proper CNF, with no image of the
witness, public pairs or dense encoding supplied. The chart uses only the
domains of independent small cells after an optional forced hub is removed.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

from extracting_a_selection_from_a_verified_public_syndrome_pair import power, weight
from near_uniform_protected_syndromes_by_affine_sampling import contraction


def zero_first(total, coordinates):
    """Lexicographically minimize binary coordinate evaluations at total one.

    Each coordinate is a packed row on the space of free coefficients.
    Return the chosen coefficient vector. The caller supplies a spanning list.
    """
    if total <= 0:
        raise ValueError("nonzero total required")
    rows = {total.bit_length()-1:(total, 1)}
    for mask in coordinates:
        rhs = 0
        while mask:
            j = mask.bit_length()-1
            if j not in rows:
                rows[j] = mask, rhs
                break
            offset, value = rows[j]
            mask ^= offset
            rhs ^= value
    answer = 0
    for j, (mask, bit) in sorted(rows.items()):
        if (answer&mask).bit_count()%2 != bit:
            answer |= 1<<j
    return answer


def features(domain, records_first):
    variables = tuple(sum(1<<j for j,x in enumerate(domain) if x[i]==bit)
                      for i in range(len(domain[0])) for bit in (0,1))
    records = tuple(1<<i for i in range(len(domain)))
    return records+variables if records_first else variables+records


@lru_cache(maxsize=4096)
def local_pivot(domain, records_first):
    selected = zero_first((1<<len(domain))-1, features(domain, records_first))
    return tuple(x for i,x in enumerate(domain) if (selected>>i)&1)


def chart(clauses):
    """Recognize private triples or pairs exposed by a four-clause hub pin.

    Result is (fixed assignment, variable tuples with allowed states).
    Return None for unsupported rows, and keep an empty local domain for NO.
    """
    grouped = defaultdict(set)
    for row in clauses:
        names = tuple(sorted(map(abs,row)))
        if len(names)!=3 or names[0]<=0 or len(set(names))!=3:
            return None
        grouped[names].add(tuple(int(-i in row) for i in names))
    count = Counter(x for names in grouped for x in names)
    shared = [i for i in count if count[i]>1]
    fixed = {}
    if shared:
        if len(shared)!=1:
            return None
        hub = shared[0]
        pins = []
        for names, forbidden in grouped.items():
            if hub not in names:
                return None
            j = names.index(hub)
            if len(forbidden)==4 and len({x[j] for x in forbidden})==1:
                pins.append((names,1-next(iter(forbidden))[j]))
        if not pins:
            return None
        names, bit = min(pins)
        del grouped[names]
        fixed = {v:bit if v==hub else 0 for v in names}
    cells = []
    for names, forbidden in sorted(grouped.items()):
        local = tuple(i for i in names if i not in fixed)
        states = tuple(tuple(x[j] for j,i in enumerate(names) if i not in fixed)
                       for x in product((0,1),repeat=3) if x not in forbidden
                       and all(x[j]==fixed[i] for j,i in enumerate(names) if i in fixed))
        cells.append((local,states))
    return fixed,cells


def public_word(clauses, *, records_first=False, order=20):
    """Return a checked assignment, or None on refusal or an empty cell.

    If some cells are ambiguous, s=order-2 binary contractions are available.
    Distinct nonzero codes force the last retained local record in each cell.
    """
    if order<2:
        raise ValueError("two slots required")
    clauses = tuple(tuple(row) for row in clauses)
    fit = chart(clauses)
    if fit is None:
        return None
    fixed,cells = fit
    chosen = fixed.copy()
    codes = {}
    for j,(scope,domain) in enumerate(cells):
        if not domain:
            return None
        states = local_pivot(domain,records_first)
        if len(states)>1:
            codes[j] = len(codes)+1
            if codes[j]>=1<<(order-2):
                return None
        chosen.update(zip(scope,states[-1],strict=True))
    if not all(any(chosen[abs(z)] == (z>0) for z in row) for row in clauses):
        raise ArithmeticError("incompatible recovered word")
    return chosen,codes


def _pivots(columns):
    basis = {}
    for x in columns:
        while x:
            j = x.bit_length()-1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return basis


def small_rank(table, total):
    """Isolate one column by dual forms at rank strictly below order."""
    cols = {}
    for t in table:
        for i in set(t):
            j = t.index(i)
            tail = t[:j]+t[j+1:]
            cols[tail] = cols.get(tail,0)|(1<<i)
    basis = _pivots(cols.values())
    if len(basis)>len(next(iter(table)))-1:
        return None
    # Extend the restriction of total to a basis of the dual column space.
    forms, dual = [], []
    for form in [total]+[1<<i for i in basis]:
        word = sum(((x&form).bit_count()%2)<<i for i,x in enumerate(basis.values()))
        if len(_pivots(dual+[word]))>len(dual):
            forms.append(form)
            dual.append(word)
    if not forms or forms[0]!=total or len(dual)!=len(basis):
        raise ValueError("total annihilates the column space")
    for bits in product((0,1),repeat=len(forms)-1):
        child = table
        for form, bit in zip(forms[1:],bits,strict=True):
            child = contraction(child,form if bit else form^total)
        if child:
            a = power(child)
            if a is None:
                raise ValueError("invalid Boolean moment relation")
            return a
    raise ValueError("nonzero tensor lost in isolation")


def low_rank_descent(table, axis, total):
    """At genuine density <=.49 this succeeds deterministically at order 20.

    total is the indicator mask of one known block, axis a Counter of E rows.
    """
    while table:
        a = small_rank(table,total)
        if a is not None:
            return a
        if len(next(iter(table)))==2:
            return None
        low = None
        for f in axis:
            child = contraction(table,f)
            if not child:
                continue
            score = weight(child,axis)
            if low is None or score<low[0]:
                low = score,child
        if low is None:
            raise ValueError("incomplete axis")
        table = low[1]
    return None
