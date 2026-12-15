"""Derive the sparse count directly from the written signed ternaries.

The proof format and numerical checker are unchanged from the public
Hall proof. No table of true labels is required by either party.
"""
from collections import Counter
from itertools import combinations

from compiling_a_hall_refutation_from_public_signed_choices import (
    Logged, Closure, Span, prepare, equation, new_indicator, positions, row_value,
    bit, times, total, ZERO, ONE, data, thin, polar, add, units, local_rows,
    pullback, finest, solver, values, right_inverse, acquire, choices)
from finding_a_common_capacity_from_sparse_odd_probes import pack, restrictions, scalar
from cubic_binary_counts_of_a_permuted_edge_list import PC, vid
from proving_the_tutte_deficit_on_the_original_even_edge_bits import (
    mark_component, fill, finish, pad, envelope)
from replay_a_printed_cubic_extension_trace import remap,verify


class DirectSpan(Span):
    """Record elimination coefficients, expanding just the requested rows."""
    def __init__(self,proof,keys):
        super().__init__(proof,keys)
        self.parents = []

    def reduce(self,p,want=False):
        v = sum(1<<self.key(m) for m in p)
        u = 0
        while v:
            i = v.bit_length()-1
            if i not in self.table:
                assert not want and p in self.proof.lines
                self.table[i] = v,u^(1<<len(self.parents))
                self.parents.append(p)
                return
            row,which = self.table[i]
            v ^= row
            u ^= which
        if want:
            self.proof.prove(p,*(self.parents[i] for i in positions(u)))


class Adder(PC):
    """Reuse the cubic arithmetic with the original proper-clause gate rules."""
    def __init__(self,proof):
        self.base = proof
        self.known = proof.lines
        self.gate = {}
        self.cache = {}

    def show(self,target,*parts):
        if target not in self.known:
            self.base.prove(target,*parts)
        return target

    def name(self,op,a,b):
        if op=='xor':
            if not (a-ONE and b-ONE) or vid(a)==vid(b):
                return a ^ b
        else:
            if not a or not b:
                return ZERO
            if a==ONE or b==ONE:
                return b if a==ONE else a
            if vid(a)==vid(b):
                self.base.field(vid(a))
                return a if a==b else ZERO
        u,v = (vid(x) * (-1 if () in x else 1) for x in (a,b))
        key = op,min(u,v),max(u,v)
        if key not in self.gate:
            z = self.base.gate(*key)
            self.base.field(z)
            self.gate[key] = bit(z)
        return self.gate[key]


def charts(n,F,menus,y):
    F,word,_ = data(n,F)
    parts = finest(n,thin(n,[polar(f) for f in F]))
    U = [a for B in parts for a in B]
    rels = solver([word(polar(f)) for f in F])[1]
    A = [add(F,q) for q in rels]
    H = [add(A,z>>len(U)) for z in solver(U+[sum(f) for f in A])[1]]
    assert y==values(H,0) and len(parts)==len(menus)
    lift = right_inverse(n,U)
    cols = [values(H,lift(1<<i))^y for i in range(len(U))]
    return parts,lift,cols,F


def slot_names(J,proof,keys,S,pads,n,F,B,lift,offset,menu):
    """In the direct test every menu point has a distinct affine label."""
    s = len(B)
    assert len(menu)==s+1
    sources = [[keys[i] for i in positions(a)] for a in B]
    axis = [row_value(X) for X in sources]
    wire = [proof.xor(X) for X in sources]
    eqs = []
    for row in local_rows(n,F,B):
        f = pullback(s,row,lambda x:lift(x<<offset))
        g,r,change = equation(f,wire,axis)
        S.reduce(g,True)
        eqs.append(proof.prove(r,g,*change))
    C = Closure(proof,wire,eqs)
    # Interpolate one indicator per vertex on the recovered affine simplex.
    points = [1 | ((pt>>offset)<<1) for pt in menu.values()]
    E = [sum(scalar(e,p)<<k for k,p in enumerate(points)) for e in units(s+1)]
    solve,ker = solver(E)
    assert not ker
    labels = {}
    raw = {}
    for i,v in enumerate(menu):
        z = solve(1<<i)
        X = [wire[r] for r in positions(z>>1)]
        g = row_value(X) ^ (ONE if z&1 else ZERO)
        key = J,v
        labels[key] = new_indicator(proof,pads,X,z&1)
        proof.field(labels[key])
        raw[key] = g
    for x,y in combinations(labels,2):
        a,b = bit(labels[x]),bit(labels[y])
        C.demand(times(raw[x],raw[y]))
        proof.prove(times(a,b),times(raw[x],raw[y]),
                    (a^raw[x],b),(b^raw[y],raw[x]))
    return labels,raw,C,axis,wire


def indicators(rows,n,F,menus,y,probes,proof,stats,*,expanded=None,span=DirectSpan):
    parts,lift,cols,F = charts(n,F,menus,y)
    keys,S,pads = prepare(proof,rows,span)
    assert len(keys)==n and len(pads)>=2
    offset=0
    label = {}
    odd = restrictions(menus,y)
    dirs = {T:odd(T) for T in probes}
    sums = {T:[] for T in dirs}
    proofrows = {T:[] for T in dirs}
    for j,(B,menu) in enumerate(zip(parts,menus)):
        names,raw,C,axis,wire = slot_names(j,proof,keys,S,pads,n,F,B,lift,offset,menu)
        stats['pivots'] += len(C.piv)
        label.update(names)
        if expanded is not None:
            for k,f in raw.items():
                use = [i for i,x in enumerate(wire) if (abs(x),) in f]
                g = f ^ total(bit(wire[i])^axis[i] for i in use)
                proof.prove(g ^ bit(names[k]),f ^ bit(names[k]),
                            *(bit(wire[i])^axis[i] for i in use))
                expanded[k] = g
        for T,(d,shifts,wanted) in dirs.items():
            assert wanted
            hits = [k for k in T if k[0]==j]
            use = [p for p in range(len(B)) if scalar(d,cols[offset+p])]
            b = ONE if shifts[j] else ZERO
            f = b ^ row_value(wire[p] for p in use)
            g = b ^ total(axis[p] for p in use)
            r = f ^ total(raw[k] for k in hits)
            C.demand(r)
            h = g ^ row_value(names[k] for k in hits)
            proof.prove(h,r,*(bit(wire[p])^axis[p] for p in use),
                       *(bit(names[k]) ^ raw[k] for k in hits))
            sums[T].append(g)
            proofrows[T].append(h)
        offset+=len(B)
    for T in dirs:
        target = ONE ^ row_value(label[k] for k in T)
        g = ONE ^ total(sums[T])
        S.reduce(g,True)
        proof.prove(target,g,*proofrows[T])
    stats['indicators'] = len(label)
    stats['distinct_odd'] = len(dirs)
    return label


def count(proof,label,T,copies,m,stats,details,*,combine=finish):
    """Split repeated occurrences into distinct capacity places per slot."""
    P = Adder(proof)
    seen = Counter()
    slots = [[] for _ in range(m*copies)]
    chosen = {}
    events = []
    for trial in T:
        names = [label[p] for p in trial]
        x = row_value(names)
        z = P.parity(pad(list(map(bit,names)),envelope(len(names))))
        P.show(ONE ^ z, ONE ^ x, z ^ x)
        marks,data = mark_component(P,names)
        events.append(data)
        for x in trial:
            i = len(chosen)
            chosen[i] = marks[label[x]]
            slots[x[0]*copies+seen[x]].append((i,label[x]))
            seen[x]+=1
    places,extra = [],[]
    for use in slots:
        assert len({v for i,v in use})==len(use)
        Y,V = fill(P,[v for i,v in use],{v:chosen[i] for i,v in use})
        places.append(Y)
        extra.append(V)
    stats['L'] = combine(P,events,places,extra)
    if details is not None:
        details.update(events=events,places=places,extra=extra)


def eliminate(proof,labels,tests,stats):
    """Failed literal propagation. Every tested extra name is affine.

    A tentative point forces all alternatives in its slot to zero.
    An odd test whose surviving points use only one slot then forces
    every other point of that slot to zero. Iterate trials and deletions.
    """
    names = {p:bit(v) for p,v in labels.items()}
    global_zeros = set()
    tests = list(dict.fromkeys(tests))
    target = {T:ONE ^ total(names[p] for p in T) for T in tests}
    for r in target.values():
        assert r in proof.lines
    while True:
        before = len(global_zeros)
        for trial in sorted(names):
            if trial in global_zeros:
                continue
            x = names[trial]
            impossible = set(global_zeros)
            for p in global_zeros:
                proof.prove(times(x,names[p]),(names[p],x))
            impossible.update(p for p in names if p[0]==trial[0] and p!=trial)
            while True:
                advanced = False
                for T in tests:
                    live = [p for p in T if p not in impossible]
                    if len({p[0] for p in live})>1:
                        continue
                    # x * (1 + sum of remaining bits) = 0.
                    h = x ^ times(x,total(names[p] for p in live))
                    proof.prove(h,(target[T],x),
                                *(times(x,names[p]) for p in T if p in impossible))
                    if not live:
                        global_zeros.add(trial)
                        stats['deleted']+=1
                        break
                    j = live[0][0]
                    for p,y in names.items():
                        if p[0]!=j or p in impossible or p in live:
                            continue
                        proof.prove(times(x,y),(h,y),
                                    *((times(y,names[q]),x) for q in live))
                        impossible.add(p)
                        advanced = True
                        stats['implications']+=1
                if trial in global_zeros or not advanced:
                    break
            for T in tests:
                if set(T) <= global_zeros:
                    proof.prove(ONE,target[T],*(names[p] for p in T))
                    return True
        if len(global_zeros)==before:
            return False


def derive(rows,slow=True,force=False,ordinary=False,details=None):
    """On supported input return a formal refutation, otherwise decline."""
    _,rows = remap(rows)
    parsed = acquire(rows)
    if parsed is None:
        return
    n,F,*_ = parsed
    table = choices(n,F)
    if table is None or table[2] is None:
        return
    M,y,_ = table
    stats = Counter()
    if ordinary:
        from finding_a_common_capacity_from_sparse_odd_probes import probes
        fixed,sparse = probes(M,y)
        T = fixed+sparse
    else:
        plan = pack(M,y,stats,slow,force)
        if not plan:
            return
        copies,T = plan
    proof = Logged(rows)
    labels = indicators(rows,n,F,M,y,T,proof,stats)
    stats['base_gates']=len(proof.gates)
    stats['base_work']=proof.steps
    if details is not None:
        details.update(labels=labels,tests=T)
    if ordinary:
        if not eliminate(proof,labels,T,stats):
            return
        assert not proof.kind['and']
    else:
        count(proof,labels,T,copies,len(M),stats,details)
    stats.update(proof.kind)
    stats['work']=proof.steps
    result=proof.certificate(rows)
    return result,dict(stats)


def compile_cut(rows,slow=True,force=False,ordinary=False):
    """Use no unsat conclusion for an unavailable chart or failed derivation."""
    try:
        proof = derive(rows,slow,force,ordinary)
        if proof is not None:
            cert,stats = proof
            stats.update(verify(rows,cert))
            return cert,stats
    except (AssertionError,KeyError,ValueError,IndexError,TypeError,StopIteration,RecursionError):
        return
