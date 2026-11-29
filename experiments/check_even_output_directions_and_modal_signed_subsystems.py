"""Check quaternary carries, folded sign obstructions, and a mixed-word acquisition rule."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_pivots_from_received_row_parities import faces
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from grouped_tree_selection import rank
from identifying_the_binary_even_outputs_of_signed_mod_four_stars import EvenOutputCode, modal_native_word
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from synthesizing_pauli_clause_updates import binary_system, parity


def divided_words(rng):
    counts = 0
    overlap = 0
    for n in range(1,6):
        for _ in range(24):
            rows = [[rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(1,7))]
                    for _ in range(rng.randrange(1,7))]
            code = EvenOutputCode(rows,n)
            expected = set()
            for colors in product(range(4),repeat=n):
                values = code.sums(colors)
                if all(v%2 == 0 for v in values):
                    expected.add(tuple(v//2 for v in values))
            actual = set()
            for word in range(1 << (n+len(code.kernel))):
                vals = code.sums(code.colors(word))
                divided = tuple(parity(b&word) for b in code.rows)
                assert vals == [2*v for v in divided]
                actual.add(divided)
            assert expected == actual and len(actual) == 2**code.dimension
            assert rank(code.binary) <= code.dimension <= n
            for s,t in combinations(code.kernel,2):
                def gamma(u):
                    return [j//2 for j in code.sums([(u>>k)&1 for k in range(n)])]
                correction = [parity(b&s&t) for b in code.binary]
                assert gamma(s^t) == [a^b^d for a,b,d in zip(gamma(s),gamma(t),correction)]
                overlap += int(any(correction))
            counts += 1
    assert overlap
    return counts,overlap


def folded_kernel():
    tables = faces()
    success = 0
    for missing,u in product(range(1,6),range(3)):
        first,second = (tables[missing,u,f] for f in (1,2))
        for a in {vertex for vertex,_ in first}:
            assert any(v == a and (a,b) in second and phase != second[a,b][0]
                       for (v,b),(phase,_) in first.items())
            success += 1
    banks = [tables[1,0,f] for f in (1,2)]
    a = min(v for v,_ in banks[0])
    opposite = next((v,b) for (v,b),(phase,_) in banks[0].items()
                    if v==a and (v,b) in banks[1] and phase!=banks[1][v,b][0])
    edges = []
    for bank in banks:
        adjacent = sorted(b for v,b in bank if v==a)
        b,d = next((b,d) for b,d in combinations(adjacent,2) if (b,d) in bank)
        choices = sorted({(a,b),(b,d),(d,a),opposite})
        edges.append([(v,w,(-1)**bank[v,w][0]) for v,w in choices])
    vertices = sorted({v for bank in edges for a,b,_ in bank for v in (a,b)})
    index = {(v,i):1+5*j+i for j,v in enumerate(vertices) for i in range(5)}
    slots = []
    for (a,b,s),(d,f,t) in product(*edges):
        for i,j,k,l in permutations(range(5),4):
            for g,h in product((-1,1),repeat=2):
                slots.append((g*index[a,i],g*s*index[b,j],h*index[d,k],h*t*index[f,l]))
    code = EvenOutputCode(slots,len(index))
    assert len(code.kernel) == 1 and code.dimension == len(index)
    exact,_ = binary_system([(r,1) for r in code.rows],len(index)+1)
    assert exact is None
    return success,len(slots),len(index),rank(code.binary),code.dimension


def mixed_chain(cells=1):
    if cells < 1:
        raise ValueError("at least one connected cell is required")
    rows = []
    pivot = cells*123+1
    def star(names,variant,repeat=1):
        nonlocal pivot
        assert len(names)==len(set(names))==60
        for _ in range(repeat):
            for flip in (1,-1):
                for j,(a,b) in enumerate(zip(names[::2],names[1::2])):
                    relative = -1 if j<15 or (j==15 and variant==0) else 1
                    rows.append((pivot if j<15 else -pivot,flip*a,flip*relative*b))
                pivot += 1
    groups = []
    for cell in range(cells):
        names = list(range(123*cell+1,123*cell+124))
        a,b = names[:61],names[61:]
        groups.append((a,b))
        for i in range(61):
            window = a[:i]+a[i+1:]
            star(window,1,repeat=6)
            if i==0:
                star(window,0)
        left,right = b[:30],b[30:]
        omitted = [(left[0],v) for v in right]+[(v,right[0]) for v in left[1:]]
        for i,(v,w) in enumerate(omitted):
            window = [b0 for b0 in b if b0 not in (v,w)]
            star(window,1)
            if i==0:
                star(window,0)
        star(a[:30]+left[:15]+right[:15],1)
    for (_,b),(a,_) in zip(groups,groups[1:]):
        star(a[:30]+b[:15]+b[30:45],1)
    return rows,groups


def mixed_control(cells):
    rows,groups = mixed_chain(cells)
    model = SignedFourChecks(rows)
    index = {v:i+1 for i,v in enumerate(model.sites)}
    slots = [[(1 if v>0 else -1)*index[abs(v)] for v in model.slots[p]] for p in model.pivots]
    code = EvenOutputCode(slots,len(index))
    assert len(code.kernel)==2*cells and code.dimension==123*cells
    incidence = nx.Graph()
    incidence.add_edges_from((abs(p),abs(a)) for p,u,v in rows for a in (u,v))
    assert nx.is_connected(incidence) and len(model.model.sites)==2*cells
    assert Counter(v for _,a,b in rows for v in (a,b)) == Counter(-v for _,a,b in rows for v in (a,b))
    colors,agreement = code.modal_subsystem()
    assert len(code.rows)-agreement==2*cells
    signed = dict(zip(model.sites,colors,strict=True))
    for a,b in groups:
        assert all(signed[v]%2 for v in a) and all(signed[v]%2==0 for v in b)
    exact,_ = binary_system([(r,1) for r in code.rows],len(index)+len(code.kernel))
    assert exact is None
    cost,word = model.round_word(signed)
    assert literal_score(rows,word) == cost and 32*cost < 3*len(rows)
    return len(rows),len(index),rank(code.binary),code.dimension,agreement,cost


def physical(rng):
    rows,_ = mixed_chain()
    results = []
    for decorated in (False,True):
        blocks = print_native(rows,decorated)[2]
        hidden,_ = transformed([row for packet in blocks for row in packet],rng)
        del blocks
        word,cost,agreement,rank = modal_native_word(hidden)
        assert rank==123 and agreement==len(rows)//30-2
        assert literal_score(hidden,word)==cost and 32*cost < 3*len(rows)
        results.append((len(hidden),cost,agreement))
    return results


if __name__ == "__main__":
    rng = Random(128651)
    print("General divided output codes and nonzero carries",divided_words(rng),flush=True)
    print("Opposite signed folded faces and actual divided ranks",folded_kernel(),flush=True)
    print("Connected mixed optima from the signed multiplicities",[mixed_control(n) for n in (1,2)],flush=True)
    print("Hidden physical words on the two input-only constructors",physical(rng),flush=True)
