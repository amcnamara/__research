"""Exact controls for guarded forest phase characters and affine pin fibers."""

from fractions import Fraction
from random import Random


def parity(x):
    return x.bit_count() % 2


def reduce_form(mask, rhs, rows):
    for pivot in sorted(rows,reverse=True):
        if mask >> pivot & 1:
            row, target = rows[pivot]
            mask ^= row
            rhs ^= target
    return mask,rhs


def echelon(equations):
    rows = {}
    for mask,target in equations:
        rem,rhs = reduce_form(mask,target,rows)
        if rem:
            rows[rem.bit_length()-1] = rem,rhs
        elif rhs:
            return None
    return rows


def character_sum(n,equations,mask=0,offset=0):
    rows = echelon(equations)
    if rows is None:
        return 0
    rem,rhs = reduce_form(mask,offset,rows)
    return 0 if rem else (-1)**rhs * (1 << (n-len(rows)))


def satisfies(x,eqs):
    return all(parity(x & a) == b for a,b in eqs)


def basis(vectors):
    rows = {}
    selected = []
    for v in vectors:
        rem,_ = reduce_form(v,0,rows)
        if rem:
            rows[rem.bit_length()-1] = rem,0
            selected.append(v)
    return selected


def combinations_of(forms):
    """All mask-indexed XOR combinations of (control, phase, affine target)."""
    result = [(0,0,0)]
    for p,s,b in forms:
        result += [(u ^ p,v ^ s,c ^ b) for u,v,c in result]
    return result


class Forest:
    def __init__(self,d,n,edges):
        self.d,self.n,self.edges = d,n,edges
        adjacency = [[] for _ in range(n)]
        for i,(u,v,*_) in enumerate(edges):
            adjacency[u].append((v,i))
            adjacency[v].append((u,i))
        self.order = []
        seen = set()
        for root in range(n):
            if root in seen:
                continue
            stack = [(root,-1,-1)]
            while stack:
                v,parent,i = stack.pop()
                assert v not in seen
                seen.add(v)
                self.order.append((v,parent,i))
                stack.extend((w,v,j) for w,j in adjacency[v] if w != parent)
        self.joins = [self.tree_join(s) for s in range(1 << n)]

    def tree_join(self,s):
        used = 0
        for v,parent,i in reversed(self.order):
            if not s >> v & 1:
                continue
            if parent == -1:
                return None
            s ^= 1 << parent
            used |= 1 << i
        return used

    def phase_equations(self,y):
        return [((1 << u) | (1 << v),parity(p & y) ^ b)
                for u,v,g,(p,b) in self.edges if satisfies(y,g)]

    def sign_on_join(self,p,offset,join):
        guards = []
        for i,(_,_,g,(a,b)) in enumerate(self.edges):
            if join >> i & 1:
                guards.extend(g)
                p ^= a
                offset ^= b
        return guards,p,offset

    def moment(self,control_prefix,p,s,offset=0):
        # Unnormalized E[1_prefix chi], integrated over all controls.
        join = self.joins[s]
        if join is None:
            return Fraction(0)
        g,a,b = self.sign_on_join(p,offset,join)
        return Fraction(character_sum(self.d,[*control_prefix,*g],a,b),1 << self.d)

    def pinned_moment(self,prefix,pins,p=0,s=0,offset=0):
        return sum(self.moment(prefix,p ^ a,s ^ j,offset ^ b)
                   for a,j,b in combinations_of(pins))/(1 << len(pins))

    def witness_flat(self,pins,y0):
        combined = combinations_of(pins)
        balanced = [q for q,(_,s,_) in enumerate(combined) if self.joins[s] is not None]
        qb = basis(balanced)
        eqs,cut_forms = [],[]
        inactive = [i for i,(_,_,g,_) in enumerate(self.edges) if not satisfies(y0,g)]
        for i in inactive:
            form = sum(((self.joins[combined[q][1]] >> i) & 1) << j for j,q in enumerate(qb))
            if len(basis([*cut_forms,form])) > len(cut_forms):
                cut_forms.append(form)
                a,b = next((a,b) for a,b in self.edges[i][2] if parity(y0 & a) != b)
                eqs.append((a,1 ^ b))
        survivors = [q for q in balanced if all(not self.joins[combined[q][1]] >> i & 1 for i in inactive)]
        sb = basis(survivors)
        for q in sb:
            a,s,b = combined[q]
            _,a,b = self.sign_on_join(a,b,self.joins[s])
            eqs.append((a,b))
        assert len(eqs) == len(qb) == len(cut_forms)+len(sb)
        assert satisfies(y0,eqs) and len(echelon(eqs)) <= len(qb) <= len(pins)
        return eqs,len(qb),len(cut_forms),len(sb)


def example():
    return Forest(4,6,[(0,1,[(3,0),(4,1)],(9,1)), (1,2,[(8,0)],(6,1)),
                       (1,3,[(5,1),(8,1)],(1,0)), (4,5,[(3,1)],(12,0))])


def exhaustive_characters(f,law):
    tests = full = 0
    for s in range(1 << f.n):
        phase = [Fraction(sum((-1)**parity(s & z) for z in zs),len(zs)) for zs in law]
        for p in range(1 << f.d):
            brute = [c*(-1)**parity(p & y) for y,c in enumerate(phase)]
            for y,value in enumerate(brute):
                prefix = [(1 << i,y >> i & 1) for i in range(f.d)]
                assert (1 << f.d)*f.moment(prefix,p,s) == value
                tests += 1
            assert f.moment([],p,s) == sum(brute)/(1 << f.d)
            full += 1
    return tests,full


def pin_examples(f):
    rng = Random(115)
    for h in range(1,5):
        for _ in range(20):
            # Include balanced phase supports, full-tree odd supports, dependent
            # pins and independent constraints involving the same active cut.
            forms = []
            for _ in range(h):
                s = rng.choice([3,6,10,48,5,12,63,rng.randrange(1 << f.n),0])
                forms.append((rng.randrange(1 << f.d),s))
            if h >= 2 and rng.randrange(4) == 0:
                forms[-1] = forms[0]
            yield forms


def flat_control(f,law):
    fibers = flats = mixed = 0
    for forms in pin_examples(f):
        h = len(forms)
        tables = []
        for y,zs in enumerate(law):
            counts = [0]*(1 << h)
            for z in zs:
                outcome = sum((parity(p & y) ^ parity(s & z)) << j
                              for j,(p,s) in enumerate(forms))
                counts[outcome] += 1
            tables.append([Fraction(c,len(zs)) for c in counts])
        for target in range(1 << h):
            pins = [(p,s,target >> j & 1) for j,(p,s) in enumerate(forms)]
            mass = sum(row[target] for row in tables)/(1 << f.d)
            assert mass == f.pinned_moment([],pins)
            if mass == 0:
                continue
            assert mass >= Fraction(1,4**h)
            fibers += 1
            for y,row in enumerate(tables):
                if not row[target]:
                    continue
                eqs,qrank,cut,sign = f.witness_flat(pins,y)
                controls = [v for v in range(1 << f.d) if satisfies(v,eqs)]
                assert len(controls)*(1 << qrank) >= 1 << f.d
                assert all(tables[v][target] >= Fraction(1,2**h) for v in controls)
                mixed += bool(cut and sign)
                flats += 1
    assert mixed
    return fibers,flats,mixed


def sharp_examples():
    for h in range(1,5):
        f = Forest(h,2*h,[(2*i,2*i+1,[(1 << i,1)],(0,0)) for i in range(h)])
        pins = [(0,3 << (2*i),1) for i in range(h)]
        assert f.pinned_moment([],pins) == Fraction(1,4**h)
        eqs,rank,cut,sign = f.witness_flat(pins,0)
        assert (rank,cut,sign) == (h,h,0) and character_sum(h,eqs) == 1
        mass = 0
        for y in range(1 << h):
            eq = f.phase_equations(y)
            zs = [z for z in range(1 << (2*h)) if satisfies(z,eq)]
            mass += Fraction(sum(satisfies(z,[(s,b) for _,s,b in pins]) for z in zs),len(zs))
        assert mass/(1 << h) == Fraction(1,4**h)


def extraction_control(f,law):
    rng = Random(1033)
    prefixes = words = 0
    tests = [(2,7,11,1),(1,2,48,0),(4,15,6,1),(2,8,21,0),(3,1,42,0)]
    def raw(y,z):
        return sum(w for w,p,s,b in tests if parity(y & p) ^ parity(z & s) == b)
    for h in (0,1,2,3):
        for _ in range(10):
            y0 = rng.randrange(1 << f.d)
            z0 = rng.choice(law[y0])
            pins = []
            for _ in range(h):
                p,s = rng.randrange(1 << f.d),rng.randrange(1 << f.n)
                pins.append((p,s,parity(y0 & p) ^ parity(z0 & s)))
            def at(prefix):
                mass = f.pinned_moment(prefix,pins)
                score = sum(w*(mass+f.pinned_moment(prefix,pins,p,s,b))/2 for w,p,s,b in tests)
                bm = bs = 0
                for y,zs in enumerate(law):
                    if satisfies(y,prefix):
                        legal = [z for z in zs if all(parity(p & y) ^ parity(s & z) == b for p,s,b in pins)]
                        denom = (1 << f.d)*len(zs)
                        bm += Fraction(len(legal),denom)
                        bs += Fraction(sum(raw(y,z) for z in legal),denom)
                assert (mass,score) == (bm,bs)
                return (score/mass) if mass else None
            prefix = []
            previous = at(prefix)
            original = previous
            for i in range(f.d):
                children = [(at([*prefix,(1 << i,b)]),b) for b in range(2)]
                value,b = min(item for item in children if item[0] is not None)
                assert value <= previous
                previous = value
                prefix.append((1 << i,b))
                prefixes += 2
            y = sum(a*b for a,b in prefix)
            eq = f.phase_equations(y) + [(s,b ^ parity(y & p)) for p,s,b in pins]
            for i in range(f.n):
                choices = []
                for b in range(2):
                    rows = [*eq,(1 << i,b)]
                    count = character_sum(f.n,rows)
                    if count:
                        score = sum(w*(count+character_sum(f.n,rows,s,c ^ parity(y & p)))
                                    for w,p,s,c in tests)
                        choices.append((Fraction(score,2*count),b))
                value,b = min(choices)
                assert value <= previous
                previous = value
                eq.append((1 << i,b))
            z = sum(a*b for a,b in eq[-f.n:])
            assert z in law[y] and satisfies(z,eq) and raw(y,z) == previous <= original
            words += 1
    return prefixes,words


if __name__ == "__main__":
    forest = example()
    law = [[z for z in range(1 << forest.n) if satisfies(z,forest.phase_equations(y))]
           for y in range(1 << forest.d)]
    conditional,global_count = exhaustive_characters(forest,law)
    print(f"{conditional} conditional and {global_count} unconditional parity characters.")
    fibers,flats,mixed = flat_control(forest,law)
    print(f"{fibers} feasible pin outcomes; {flats} witness flats, {mixed} using both cut and sign equations.")
    sharp_examples()
    prefixes,words = extraction_control(forest,law)
    print(f"Exact 4^(-h) for h=1..4; {prefixes} control-prefix comparisons, {words} greedy pinned words.")
