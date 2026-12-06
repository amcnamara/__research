"""Verify fixed normalized phases on all signed rows, arbitrary Boolean soundness and native words."""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from random import Random

from check_exactly_five_uses_on_the_signed_rainbow_sat_promise import NEGATIVE, POSITIVE, actual_sat, image_digest
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from five_use_sat_with_the_received_majority_rainbow_gauge import COLORS, PORT, compile_fixed, decoded_role, fixed_block, shifted


def unit_closure(rows, given):
    occurrences=defaultdict(list)
    for i,row in enumerate(rows):
        for lit in row:
            occurrences[-lit].append(i)
    assigned={}
    pending=deque(given)
    while pending:
        lit=pending.popleft()
        if abs(lit) in assigned:
            assert assigned[abs(lit)]==(lit>0)
            continue
        assigned[abs(lit)]=lit>0
        for i in occurrences[lit]:
            row=rows[i]
            if any(assigned.get(abs(x))==(x>0) for x in row):
                continue
            open_bits=[x for x in row if abs(x) not in assigned]
            assert open_bits
            if len(open_bits)==1:
                pending.append(open_bits[0])
    return assigned


def literal_controls():
    block=fixed_block()
    assert len(block.rows)==len({frozenset(r) for r in block.rows})==3033
    assert len(block.phases)==2790
    assert all(len(set(map(abs,r)))==3 for r in block.rows)
    signed=Counter(a for r in block.rows for a in r)
    assert all(signed[-v]<=2 and signed[v]+signed[-v]<=5 for v in range(1,2791))
    assert all(len({(block.phases[abs(lit)-1][k]-(lit<0))%3 for lit in r})==3
               for k in COLORS for r in block.rows)
    forced=0
    for u,outputs in block.tasks.items():
        values=unit_closure(block.rows,(block.root_names[u],-block.root_names[shifted(u,1)]))
        assert all(values[abs(x)]==(x>0) for x in outputs)
        forced += len(outputs)
    assert forced==720
    graph=tuple(block.root_names)
    lines=[(u,shifted(u,1),shifted(u,-1)) for u in graph if u==min(u,shifted(u,1),shifted(u,-1))]
    triangles=[frozenset((x,y,tuple(3-a-b for a,b in zip(x,y))))
               for x,y in combinations(graph,2) if all(a!=b for a,b in zip(x,y))]
    triangles=set(triangles)
    winners={frozenset(w) for w in product(*lines) if all(set(w)&line for line in triangles)}
    assert len(triangles)==36 and len(winners)==9
    assert winners=={frozenset(v for v in graph if v[j]==c) for j,c in product(COLORS,repeat=2)}
    options=tuple(product(COLORS,repeat=2))
    def separate(s):
        return len({r for a,b in s for r in ((a,(b-1)%3),((a-1)%3,b))})==9
    assert not any(separate(s) for s in combinations(options,5))
    assert sum(separate(s) for s in combinations(options,6))==27 and separate(PORT)
    for role,c in product((0,1),COLORS):
        matches=[b for b in product((0,1),repeat=6)
                 if all((u[role]!=c or x) and ((u[role]-1)%3!=c or not x) for u,x in zip(PORT,b))]
        assert len(matches)==4 and all(decoded_role(b)==role for b in matches)
    print("literal fixed-sign tests",3*len(block.rows),"free-private forced flags",forced,
          "root transversal enumeration",3**9,len(winners),flush=True)


def test_images():
    for honest,old in ((True,POSITIVE), (False,NEGATIVE)):
        image=compile_fixed(old)
        rows=tuple(image.rows())
        signed=Counter(x for r in rows for x in r)
        n=max(map(abs,signed))
        histogram=Counter((signed[v]+signed[-v],signed[-v]) for v in range(1,n+1))
        assert len(rows)==18198 and n==16632
        assert all(d<=5 and neg<=2 for d,neg in histogram)
        print("checking signed literal SAT",honest,n,len(rows),flush=True)
        sat=actual_sat(rows)
        assert honest==(sat is not None)
        if honest:
            decoded=image.decode(sat)
            assert all(sum(decoded[v] for v in r)==1 for r in old)
            sources=[dict(enumerate(b)) for b in product((0,1),repeat=6) if all(sum(b[v] for v in r)==1 for r in old)]
            assert len(sources)==3
            for solution in sources:
                c=image.phases(solution)
                for a in COLORS:
                    word={v:int(t==a) for v,t in c.items()}
                    assert boolean_score(rows,word)==0 and image.decode(word)==solution
            c=image.phases(sources[0])
        reg,copies=regularize_five(rows)
        counts=Counter(lit for r in reg for lit in r)
        assert len(reg)==415800 and len(copies)==249480
        assert all(counts[i]+counts[-i]==5 and counts[i]>counts[-i] for i in range(1,len(copies)+1))
        assert len({frozenset(r) for r in reg})==len(reg)
        if honest:
            phases={p:(c[v]+s)%3 for (v,s,_),p in copies.items()}
            assert all(len({(phases[abs(lit)]-(lit<0))%3 for lit in r})==3 for r in reg)
            word={v:int(t==0) for v,t in phases.items()}
        else:
            word={p:1 for p in copies.values()}
        expected=0 if honest else 540*6
        assert boolean_score(reg,word)==expected
        # Reconstruct the gauge from actual signed counts after a hidden switch.
        rng=Random(52510445)
        flips=[0]+[rng.randrange(2) for _ in copies]
        hidden=tuple(tuple(x*(-1 if flips[abs(x)] else 1) for x in r) for r in reg)
        observed=Counter(x for r in hidden for x in r)
        gauge={v:int(observed[-v]>observed[v]) for v in range(1,len(flips))}
        assert all(gauge[v]==flips[v] for v in gauge)
        if honest:
            assert all(len({(phases[abs(x)]-((x<0)^gauge[abs(x)]))%3 for x in r})==3 for r in hidden)
        returned={v:bit^gauge[v] for v,bit in word.items()}
        native=tuple(complete_native(hidden,returned,d) for d in (False,True))
        assert all(s[2]==expected for s in native)
        assert boolean_score(hidden,{v:1^gauge[v] for v in gauge})==3240
        print("honest",honest,"raw histogram",sorted(histogram.items()),"received",image_digest(hidden),
              "full",expected,"signed-majority",3240,"native",native,flush=True)


if __name__ == "__main__":
    literal_controls()
    test_images()
