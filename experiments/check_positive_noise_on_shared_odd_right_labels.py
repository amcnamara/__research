"""Price the actual inner channel and transport the resulting folded bits through the physical printers."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from odd_right_labels_for_conditioned_folded_sat_queries import (
    SharedRightCharacters, folded_right_bit, inner_prices, middle_level_pass_certificate, project,
)


def diagnostic_tuple(k):
    rows = sum((contradictory_source(9*j) for j in range(k)),[])
    model = SharedRightCharacters(rows)
    scopes = [tuple(range(9*j+1,9*j+4)) for j in range(k)]
    labels = model.right_labels(scopes)
    domain = sum(1<<y for y in range(8**k) if all(((y>>(3*j))&7)!=7 for j in range(k)))
    return labels,domain,(1<<k)-1


def noisy_atoms():
    tested = atoms = 0
    for k in (1,2):
        labels,domain,target = diagnostic_tuple(k)
        for coords in product(range(3),repeat=k):
            pi = {y:project(y,coords) for y in labels}
            for e in (F(0),F(1,32),F(1,8),F(1,2)):
                even = failed = F(0)
                for f in range(1<<(1<<k)):
                    pivot = (f>>target)&1
                    flips = [y for y in labels if (f>>pi[y])&1]
                    forced = sum(1<<y for y in labels if y not in flips)
                    for flags in product((0,1),repeat=len(flips)):
                        mass = e**sum(flags)*(1-e)**(len(flips)-sum(flags))/(2*(1<<(1<<k)))
                        change = forced|sum(b<<y for y,b in zip(flips,flags))
                        # The uniform first character is fair; these two masks realize both outcomes.
                        for g in (0,1<<labels[0]):
                            a,b = (folded_right_bit(labels,domain,h) for h in (g,g^change))
                            even += mass*((pivot+a+b)%2==0)
                            failed += mass*(pivot==a==b==0)
                            atoms += 1
                assert (even,failed)==inner_prices(labels,coords,target,e)
                assert failed <= min(1,e*len(labels))/8
                tested += 1
    return tested,atoms


def schedule():
    t = 1<<25
    midpoint = 25+1810*(t//2)
    assert midpoint==30366760985
    assert 2*10**10/F(69,100)+2 < midpoint
    const = (1+F(1,t))**2/(1-F(2,t)-F(1,t)*(1-F(1,t)))
    assert const < F(101,100) and const*F(5,64)<F(3,32)
    # If u <= 28 billion, even the worst 3^u character misses the original NO loss floor.
    early = (74*t)//100
    assert 3**5<2**8
    assert F(8,5)*28*10**9+7 < 25+1810*early
    assert const*(F(early,t)+(1-F(early,t))/128)/8 < F(3,32)
    for u in (1,11,10**7,10**12):
        rows = contradictory_source()
        model = SharedRightCharacters(rows)
        assert middle_level_pass_certificate(rows,model,u)==(u!=10**12)
    return t,midpoint,early,const


def diagonal_prices():
    tested = 0
    for p in range(1,4):
        labels = [sum((v|(v<<3))<<(6*j) for j,v in enumerate(xs))
                  for xs in product(range(1,8),repeat=p)]
        for same in range(p+1):
            coordinates = (0,0)*same+(0,1)*(p-same)
            sizes = Counter(project(y,coordinates) for y in labels)
            upper = 4**p
            assert max(sizes.values())<=upper and len(labels)==7**p
            for e in (F(1,7**p),F(2,7**p),F(1,32)):
                _,price = inner_prices(labels,coordinates,0,e)
                assert 8*price<=min(1,e*len(labels))
                c = F(2,5)*(len(labels)-upper)*min(e,F(1,upper))
                # 1-exp(-c) >= c/(1+c), giving a rational check on the lower price.
                assert 8*price >= c/(1+c)
                tested += 1
    return tested


def actual_stars(noise_bits, *, diagnostic=None, inspect_numbered=None):
    labels,domain,target = diagnostic_tuple(2) if diagnostic is None else diagnostic
    rng = Random(87933)
    names,exterior = {},{}
    stars = []
    for coordinates in product(range(3),repeat=2):
        pi = [project(y,coordinates) for y in range(64)]
        for f0 in range(8):
            star = []
            used = set()
            for bank,f in enumerate((f0,f0^15)):
                available = sum(1<<y for y in range(64) if (f>>pi[y])&1)&domain
                for _ in range(15):
                    while True:
                        g = rng.getrandbits(64)&domain
                        noise = available
                        for _ in range(noise_bits):
                            noise &= rng.getrandbits(64)
                        h = g^(domain^available)^noise
                        addresses = [min(v,domain^v) for v in (g,h)]
                        if len(set(addresses))==2 and used.isdisjoint(addresses):
                            break
                        if f==0:
                            # This f and its complement always use the same folded address at zero
                            # optional flips. The proper test has no positive-side rows here.
                            break
                    if len(set(addresses))!=2:
                        break
                    used.update(addresses)
                    pair = []
                    for v,a in zip((g,h),addresses):
                        name = names.setdefault(a,len(names)+1)
                        value = folded_right_bit(labels,domain,a)
                        assert exterior.setdefault(name,value)==value
                        pair.append(name if a==v else -name)
                    star.append(tuple(pair))
                if len(star)!=15*(bank+1):
                    break
            if len(star)==30:
                stars.append((star,(f0>>target)&1))
    rows = []
    word = dict(exterior)
    for index,(star,bit) in enumerate(stars):
        for partner in (0,1):
            p = len(names)+1+2*index+partner
            word[p] = bit
            sign = (-1)**partner
            rows.extend(((p if j<15 else -p),sign*a,sign*b) for j,(a,b) in enumerate(star))
    assert len(stars)==63
    cost = literal_score(rows,word)
    even = sum(sum(word[abs(v)]^(v<0) for v in row)%2==0 for row in rows)
    if noise_bits in (2,3):
        assert cost>0 and even>0 and (32*cost<3*len(rows)) == (noise_bits==3)
    hidden = []
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        canonical = lift_named_word(rows,word,decorated)
        numbered = [r for block in blocks for r in block]
        if inspect_numbered is not None:
            inspect_numbered(numbered, exterior, {p: bit for p, bit in word.items() if p not in exterior})
        received,rename = transformed(numbered,rng)
        completed = {abs(v):canonical[u]^(v<0) for u,v in rename.items()}
        assert literal_score(received,completed)==cost
        hidden.append(len(received))
    return len(stars),len(rows),even,cost,hidden


if __name__=="__main__":
    print("Exact fixed-question prices and literal folded noise atoms",noisy_atoms())
    print("Registered schedule levels, middle exponent, lower-bound split and copy factor",schedule())
    print("Exact scaled-noise diagonal prices on all coordinate types up to three pairs",diagonal_prices())
    print("Sampled proper stars, sign-paired rows, even rows, native loss and concealed print sizes",
          [actual_stars(b) for b in (2,3)])
