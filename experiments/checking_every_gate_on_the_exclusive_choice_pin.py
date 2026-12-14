"""Read every signed gate back onto the same two child ideals.

The public matching call sees just the received clauses. For the degree
audit only, use the writer's signed primary positions and input chart.
All gate and receive-side parity identities are checked as polynomials.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import factorial

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import fixture
from dynamic_degree_on_both_exclusive_choice_pins import positions, reduce_row, rows
from local_prime_equations_for_a_first_public_prism_pair import pins
from matching_the_affine_syndromes_of_hidden_choice_blocks import read


def inverse(forms):
    """Rows of affine inverse in constant-first notation."""
    n = len(forms)
    T = {0:(1,1)}
    for i,v in enumerate(forms):
        a = 2 << i
        while v:
            j = v.bit_length()-1
            if j not in T:
                T[j] = (v,a)
                break
            u,b = T[j]
            a ^= b
            v ^= u
        assert v
    ans = []
    for j in range(1,n+1):
        v,a = T[j]
        for h in positions(v ^ (1 << j)):
            a ^= 1 if not h else ans[h-1]
        ans.append(a)
    return ans


def join(space, v):
    v = reduce_row(space,v)
    if v:
        space[v.bit_length()-1] = v


def grouped(printed, fixed):
    blocks = defaultdict(set)
    forbidden = defaultdict(set)
    for row in printed:
        if any(fixed.get(abs(a)) == int(a>0) for a in row):
            continue
        g = tuple(sorted((a for a in row if abs(a) not in fixed),key=abs))
        forbidden[tuple(map(abs,g))].add(g)
    for ids,S in forbidden.items():
        if len(S) == 4:
            assert len(ids) == 3
            parity, = set(sum(a<0 for a in g)%2 for g in S)
            blocks['xor'].add((*ids,1-parity))
        else:
            g, = S
            blocks[len(ids)].add(g)
    assert set(blocks) == {'xor',2,3}
    return blocks


def translate(k,pin,sign):
    n,F,H,printed,mark,keys,L = fixture(k,pin,sign)
    assert (n,F) == rows(k,pin)
    # Use low coordinates for 1 and the primaries in the quadratic basis.
    mon = [sum(1<<i for i in I) for s in range(3) for I in combinations(range(n),s)]
    index = {mask:i for i,mask in enumerate(mon)}
    def affine_product(a,b):
        total = 0
        for r in positions(a):
            for t in positions(b):
                total ^= 1 << index[mon[r]|mon[t]]
        return total

    mapped = inverse(L)
    assert abs(keys[0]) == mark and (keys[0] > 0) == bool(sign)
    base = {abs(key):f^int(key<0) for key,f in zip(keys,mapped,strict=True)}
    assert len(base) == n
    for i,u in enumerate(L):
        a = u&1
        for j in positions(u >> 1):
            a ^= mapped[j]
        assert a == 2 << i
    given,mixed = {},{}
    for f in F:
        join(given,sum(1 << index[m] for m in f))
    for f in H:
        total = 0
        for m in f:
            t = 1
            for r in positions(m):
                t = affine_product(t,mapped[r])
            total ^= t
        assert reduce_row(given,total) == 0
        join(mixed,total)
    assert len(mixed) == len(given)

    fixed = pins(printed)
    assert len(fixed) == 3 and not (base.keys() & fixed.keys())
    groups = grouped(printed,fixed)
    images = {**base,**fixed}
    pairs = set()
    # A signed AND output has potentially complemented factors and output.
    for row in groups[3]:
        out, = [a for a in row if abs(a) not in base]
        a,b = [-v for v in row if v != out]
        assert abs(out) not in images
        images[abs(out)] = (affine_product(images[abs(a)] ^ (a<0),
                                           images[abs(b)] ^ (b<0)) ^ (out<0))
        pairs.update((frozenset((-out,a)),frozenset((-out,b))))
    assert pairs == set(map(frozenset,groups[2]))
    assert len(printed) == 7+3*len(groups[3])+4*len(groups['xor'])
    # Recover a degree-two section for the private linear wires. Every
    # dependent parity gives a residual consequence, not a definitional wire.
    pivots,residual = {},{}
    checks = 0
    for *names,value in sorted(groups['xor']):
        mask = 0
        for name in names:
            if name in images:
                value ^= images[name]
            else:
                mask ^= 1 << name
        while mask:
            i = mask.bit_length()-1
            if i not in pivots:
                pivots[i] = mask,value
                break
            q,a = pivots[i]
            mask ^= q
            value ^= a
        if not mask:
            assert reduce_row(given,value) == 0
            join(residual,value)
            checks += 1
    assert len(residual) == len(given) == checks
    for name,(mask,value) in sorted(pivots.items()):
        for other in positions(mask ^ (1 << name)):
            value ^= images[other]
        images[name] = value
    assert set(images) == {abs(i) for row in printed for i in row}
    assert max(p.bit_length() for p in images.values()) <= len(mon)
    kinds = Counter()
    for i,j,l,b in groups['xor']:
        eq = images[i]^images[j]^images[l]^b
        assert reduce_row(given,eq) == 0
        kinds['residual' if eq else 'definition'] += 1

    assert kinds == {'definition':len(pivots),'residual':len(given)}

    # A physical word need not come from a valid lifted assignment, so test
    # the actual signed result clause by clause and then decode its primaries.
    status,word,log = read(printed)
    if pin == 1:
        assert status == 'empty' and word is None and log[-1][0] == 'Hall'
        assert tuple(map(len,log[-1][1:])) == (k+1,k)
        decision = 'Hall'
    else:
        assert status == 'verified'
        assert all(any(word[abs(i)] == (i>0) for i in row) for row in printed)
        y = sum((word[abs(a)] ^ (a<0)) << i for i,a in enumerate(keys))
        x = sum((((h>>1 & y).bit_count() ^ h)&1) << j for j,h in enumerate(L))
        assert x >> (n-1) == 0 and all(
            sum((x&t)==t for t in f)%2 == 0 for f in F)
        decision = x
    # Expand the entire good fiber through this independently chosen
    # section. Check the empty child by counting the holes, as above.
    other = 0
    if pin != 1:
        for perm in permutations(range(k)):
            x = sum(1<<(j*(k+1)+i) for j,i in enumerate(perm))
            mask = sum(1<<j for j,t in enumerate(mon) if x&t == t)
            out = {i:(e&mask).bit_count()%2 for i,e in images.items()}
            assert all(any(out[abs(i)] == (i>0) for i in row) for row in printed)
            other += 1
        assert other == factorial(k)
    print('k pin sign, clauses names AND XOR rank, decision, lifted',
          k,pin,sign,len(printed),len(images),len(groups[3]),len(pivots),
          len(residual),decision,other,flush=True)
    return len(images),len(printed),other


if __name__ == '__main__':
    for k in range(2,6):
        for pin in (None,0,1):
            first = translate(k,pin,0)
            assert translate(k,pin,1) == first
