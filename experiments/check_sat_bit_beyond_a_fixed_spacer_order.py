"""Verify the invisible Boolean tables, native order permutation and the physical SAT sector gap."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from types import SimpleNamespace

from crossed_control_rows_on_the_xor_path import CONTROLS
from fields_at_a_given_spacer_order import color_series, first_field
from sat_bit_beyond_a_fixed_spacer_order import ProtectedCutOrder, decision_strengths, print_cut
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles


def literal_series():
    checked = 0
    for ell in range(2,11):
        for c,f,b in product(range(2),repeat=3):
            for outside in ((1,0,0,1),(0,1,1,0)):
                prefix = [*outside,1,0,1]
                suffix = [0,1,1,*reversed(outside)]
                def coeff(marked):
                    gap = ell-int(marked)
                    letters = prefix+[c]+[b]*gap+[f]+[b]*(2*ell-gap)+suffix
                    return color_series(letters,ell+1,probe=1,demand=len(letters)-2)
                off, on = coeff(False), coeff(True)
                assert off[:ell] == on[:ell]
                assert F(on[ell]-off[ell],off[0]) == (first_field(ell) if b and not (c or f) else 0)
                if not b:
                    assert on == off
                checked += ell+1
    return checked


def scaled_layout(source,ell,c=2,replicas=1):
    cut = GuardedCut(source,1,len(source)*3)
    code = NeutralCutCycles(cut,replicas)
    a = 2*ell*((4*c+2*ell-1)//(2*ell))
    work = (code.width*c+3)*a
    equalities = ell*work+3*ell+7
    ring = SimpleNamespace(sites=code.width, repeats=a, work=work,
                           equalities=equalities,total=work+equalities+1)
    return ProtectedCutOrder(code,ring,ell-1,c)


def expanded(layout, enabled):
    """Independently list all original occurrences using the unsigned endpoints and each candidate sign."""
    code, c, a, ell = layout.code, layout.controls, layout.ring.repeats, layout.distance
    blocks = []
    for t,(i,j,sign) in enumerate(code.cut.edges):
        start,end = code.term_ports[t]
        for rep in range(code.replication):
            ports = ((start+2*rep,start+2*rep+1), ((end & ~1)+2*rep,(end & ~1)+2*rep+1))
            for family in range(2):
                for twist in range(2):
                    batch = 2*family+twist
                    for left_rail,site in enumerate(ports[0]):
                        right_rail = left_rail ^ twist
                        other = ports[1][right_rail]
                        for u,v in product(range(c),repeat=2):
                            left = (site*c+u)*a+batch*c+v
                            right = (other*c+v)*a+batch*c+u
                            mark = twist == sign if not family else (t >= len(code.cut.edges)-code.cut.bonus and right_rail == 1)
                            blocks.append((left,right,mark and enabled))
    native = []
    clock = layout.ring.work
    used = set()
    for left,right,active in blocks:
        assert left not in used and right not in used and left != right
        used.update((left,right))
        cut = ell-int(active)
        native.extend((left,*range(clock,clock+cut),right,*range(clock+cut,clock+2*ell)))
        clock += 2*ell
    for w in range(layout.ring.work):
        if w not in used:
            native.append(w)
            native.extend(range(clock,clock+ell))
            clock += ell
    native.extend(range(clock,layout.ring.total))
    demand = layout.demand_after
    native[demand],native[-1] = native[-1],native[demand]
    return native


def permutations():
    positions = stable = 0
    rows = [(1,2,3)]
    for ell in (2,3,5):
        left = scaled_layout(rows,ell)
        right = scaled_layout([(-1,2,-3)],ell)
        for L in (left,right):
            for enabled in (False,True):
                actual = [L.original(i,activate=enabled) for i in range(L.ring.total)]
                assert actual == expanded(L,enabled)
                assert sorted(actual) == list(range(L.ring.total))
                positions += len(actual)
        assert expanded(left,False) == expanded(right,False)
        for pos in range(left.ring.total):
            a,b = left.original(pos),right.original(pos)
            if a != b:
                block,slot = divmod(pos,2*(ell+1))
                assert slot in (ell,ell+1) and block < left.blocks
                assert left.macro(block)[:2] == right.macro(block)[:2]
            else:
                stable += 1
    return positions,stable


def native_scores():
    low,high = F(2,9),F(11,8)
    mu = low,high
    checked = 0
    for signs in product((-1,1),repeat=3):
        L = scaled_layout([tuple(s*i for i,s in enumerate(signs,1))],2,c=1)
        cut, code, a = L.code.cut,L.code,L.ring.repeats
        pairs = [(x//a,y//a) for k in range(L.blocks) for x,y,active in (L.macro(k),) if active]
        for bits in product(range(2),repeat=cut.variables):
            bits = (0,*bits)
            word = code.word(bits)
            value = sum(mu[word[i]]*mu[word[j]] for i,j in pairs)
            base = 2*low*high*len(cut.edges)
            expected = base+(high-low)**2*cut.score(bits)+cut.bonus*mu[1-bits[cut.anchor]]*(high+low)
            assert value == expected and all(i != j for i,j in pairs)
            checked += 1
    return checked


def opposite_promises(rng):
    yes = [(1,2,3)]*8
    no = [tuple(s*j for j,s in enumerate(signs,1)) for signs in product((-1,1),repeat=3)]
    small = [print_cut(rows,F(1,8),8,2,replication=1)[0] for rows in (yes,no)]
    a,b = small
    assert (a.code.layers,a.code.sizes,a.blocks,a.demand_after) == (b.code.layers,b.code.sizes,b.blocks,b.demand_after)
    for t in range(len(a.code.cut.edges)):
        for code in (a,b):
            assert code.term_sign(t,code.row) == code.code.cut.edges[t][2]
    marks = protected = 0
    for _ in range(320):
        block = rng.randrange(a.blocks)
        ell = a.distance
        start = 2*(ell+1)*block
        assert a.macro(block)[:2] == b.macro(block)[:2]
        buffer = a.ring.row(a.ring.work+2*ell*block)
        for L in small:
            literals = [L.row(start+i) for i in range(2*(ell+1))]
            work1, work2, marked = L.macro(block)
            direct = ([L.ring.row(work1)]+[buffer]*(ell-int(marked))+[L.ring.row(work2)]
                      +[buffer]*(ell+int(marked)))
            assert literals == direct
            assert work1//(CONTROLS*L.ring.repeats) != work2//(CONTROLS*L.ring.repeats)
            marks += int(marked)
        for pos in range(start,start+2*(ell+1)):
            assert a.original(pos,activate=False) == b.original(pos,activate=False)
            protected += 1
    maxima = []
    for L in small:
        cut = L.code.cut
        values = [max(cut.score(cut.completion(old,y,0)) for old in product(range(2),repeat=3)) for y in range(2)]
        maxima.append(values)
    assert maxima == [[64,65],[64,63]]
    records = []
    for retained in (1,2,3,5,8,12):
        L, c = print_cut(yes, F(1,8),8,retained)
        m,rep = L.code.cut.m,L.code.replication
        guaranteed = c['signal']*rep*m*F(1,8)/8
        assert guaranteed >= 16*m and c['error']*L.code.width <= guaranteed/4
        assert L.ring.equalities >= L.distance*L.ring.work+2*L.distance+1
        term = len(L.code.cut.edges)-1
        assert L.term_sign(term,L.row) == 1
        assert L.row(L.demand_after) == L.ring.row(L.ring.total-1)
        records.append((retained,c['coupling'],rep.bit_length(),L.ring.total.bit_length(),int(guaranteed)))
    return marks,protected,maxima,records


def hidden_queries():
    comparisons = 0
    for m in (4,8,12):
        k = m//4
        full = (1 << m)-1
        for t in range(m+1):
            group = Counter()
            hits = 0
            for h in range(full+1):
                queried = []
                known = 0
                for j in range(t):
                    left = [i for i in range(m) if i not in queried]
                    v = left[(known.bit_count()+2*j) % len(left)]
                    queried.append(v)
                    known |= h & (1 << v)
                group[tuple((v,h >> v & 1) for v in queried)] += 1
                hits += (known^h).bit_count() <= k
            assert len(group) == 1 << t and set(group.values()) == {1 << (m-t)}
            assert hits == (1 << t)*sum(comb(m-t,d) for d in range(min(k,m-t)+1))
            comparisons += 1
    return comparisons


if __name__ == '__main__':
    print("protected native color coefficients at complete Boolean controls",literal_series(),flush=True)
    print("expanded original indices and stable sign-pair positions",permutations(),flush=True)
    print("direct signed physical pair scores on all orientations",native_scores(),flush=True)
    print("active probes, protected indices, opposing maxima, original fixed-strength certificates",
          opposite_promises(Random(2841284)),flush=True)
    print("adaptive transcript and unread Hamming-ball controls",hidden_queries(),flush=True)
