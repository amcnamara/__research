"""Verify shared Boolean addresses, exact Fano supports and an unsatisfiable proper five-occurrence input."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from odd_right_labels_for_conditioned_folded_sat_queries import (
    SharedRightCharacters, folded_right_bit, local_word, odd_representation, project, three_failed_clauses,
)


def forbid(scope,corner):
    return tuple((-v if corner>>j&1 else v) for j,v in enumerate(scope))


def false(row,word):
    return all(word[abs(v)]==int(v<0) for v in row)


def contradictory_source(shift=0):
    x,y,z,a,b,c,d,e,f = range(shift+1,shift+10)
    rows = []
    for pivot,u,v in ((x,a,b),(y,c,d),(z,e,f)):
        rows.extend((pivot,s*u,t*v) for s,t in product((-1,1),repeat=2))
    return rows+[(-x,-y,-z),(-a,-c,-e),(-b,-d,-f)]


def signed_addresses():
    scope = (1,2,3)
    cases = patched = addresses = 0
    for count in range(1,6):
        for forbidden in combinations(range(8),count):
            allowed = set(range(8))-set(forbidden)
            clauses = [forbid(scope,v) for v in forbidden]
            for target in range(8):
                preferred = {v:(target>>j)&1 for j,v in enumerate(scope)}
                model = SharedRightCharacters(clauses,preferred)
                labels = model.right_labels((scope,))
                available = odd_representation(allowed,target)
                assert set(labels)<=allowed and len(labels) in (1,3)
                assert bool(model.patched)==(available is None)
                if model.patched:
                    assert count>=4
                patched += bool(model.patched)
                cases += 1
                x = local_word(scope,model.word)
                assert all(sum(v>>j&1 for v in labels)%2 == (x>>j&1) for j in range(3))
                raw = {}
                for v in forbidden:
                    domain = 255^(1<<v)
                    for mask in range(256):
                        if mask & ~domain:
                            continue
                        answer = folded_right_bit(labels,domain,mask)
                        assert answer == sum(mask>>point&1 for point in labels)%2
                        name = min(mask,domain^mask)
                        named = answer^(mask!=name)
                        assert raw.setdefault(name,named)==named
                        addresses += 1
    return cases,patched,addresses


def fano():
    points = range(1,8)
    lines = [frozenset(v for v in points if (a&v).bit_count()%2==0) for a in points]
    assert all(len(a&b)%2==1 for a,b in product(lines,repeat=2))
    singles = [set(p) for p in combinations(points,3)
               if all(len(set(p)&line)%2==1 for line in lines)]
    assert set(map(frozenset,singles))==set(lines)
    minimum_maps = [p for p in permutations(points)
                    if all(frozenset(p[i-1] for i in l) in lines for l in lines)]
    assert len(minimum_maps)==168
    values = three_failed_clauses()
    assert len(set(values))==19
    for box in product(lines,repeat=3):
        assert sum(all(v in l for v,l in zip(row,box)) for row in values)%2==1
    for coordinates in product(range(3),repeat=3):
        parity = Counter(project(a|(b<<3)|(c<<6),coordinates) for a,b,c in values)
        assert {v for v,k in parity.items() if k%2}=={0}
    # If weight 17 existed, all but one first and one second line would have occurrence sum seven.
    for big_left,big_right in product(lines,repeat=2):
        for x in set(points)-big_left:
            left = [l for l in lines if x in l]
            assert len(left)==3 and big_left not in left
            for y in set(points)-big_right:
                right_mass = (sum(9 if y in l and l==big_right else 7 for l in lines if y in l)-17)//2
                assert right_mass==2 and (len(left)-right_mass)%2==1
    return len(singles),len(minimum_maps),len(values),len(lines)**3


def unconditioned_diagnostics():
    rng = Random(37191)
    base = contradictory_source()
    assert set(Counter(abs(v) for row in base for v in row).values())=={5}
    optimum = min(sum(false(row,dict(enumerate(bits,1))) for row in base) for bits in product((0,1),repeat=9))
    assert optimum==1
    clauses = sum((contradictory_source(9*j) for j in range(3)),[])
    model = SharedRightCharacters(clauses)
    assert len(model.patched)==9 and sum(false(row,model.word) for row in clauses)==3
    seen = 0
    for n in (1,2,3):
        scopes = [tuple(range(9*j+1,9*j+4)) for j in range(n)]
        labels = model.right_labels(scopes)
        assert len(labels)==(3,7,19)[n-1]
        domain = sum(1<<y for y in range(8**n) if all((y>>(3*j))&7!=7 for j in range(n)))
        for coords in product(range(3),repeat=n):
            pi = [project(y,coords) for y in range(8**n)]
            target = (1<<n)-1
            for f in range(1<<(1<<n)):
                g = rng.getrandbits(8**n)&domain
                toggles = sum(1<<y for y,v in enumerate(pi) if not (f>>v)&1)&domain
                h = g^toggles
                bits = (f>>target&1,folded_right_bit(labels,domain,g),folded_right_bit(labels,domain,h))
                assert sum(bits)%2==1
                seen += 1
    return len(base),optimum,len(model.patched),seen


if __name__=="__main__":
    print("Local source/word pairs, required disjoint patches and shared address evaluations",signed_addresses())
    print("Minimum one-clause sets, minimum two-clause permutations, three-clause size and boxes",fano())
    print("Unsatisfiable proper source rows, optimum loss, patched scopes and zero-noise ternary words",
          unconditioned_diagnostics())
