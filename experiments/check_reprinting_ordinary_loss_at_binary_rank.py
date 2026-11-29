"""Check row counts, bijections, homogeneous character layers and both native prints."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from affine_orbit_tests_for_native_pair_merges import coordinate_solver
from check_boolean_formulas_in_one_quaternary_tree import native_scores
from check_ordinary_clauses_on_signed_carry_orbits import corner_row
from check_winding_at_signed_five_row_junctions import conditional_atom
from reprinting_ordinary_loss_at_binary_rank import OrdinaryRankPrint
from winding_at_signed_five_row_junctions import COLD, thermal_table


def profile(rows, word):
    result = [0]*4
    for row in rows:
        result[sum(((word >> (abs(lit)-1)) & 1) ^ (lit < 0) for lit in row)] += 1
    return tuple(result)


def parity_star(cells):
    return tuple(corner_row((1,2*i+2,2*i+3),bad)
                 for i in range(cells) for bad in range(8) if bad.bit_count() % 2)


def even_path(rank):
    return tuple(corner_row((1+i,2+i,rank+2),bad)
                 for i in range(rank) for bad in range(8) if ((bad&1)^((bad>>1)&1)))


def exhaustive_reprints():
    rng = Random(536)
    constant = tuple(corner_row((1,3,6),bad) for bad in range(8))
    examples = [((),4),(constant,7),(constant[:-1],7),(parity_star(1),3),
                (parity_star(2),6),(parity_star(3),7),(even_path(3),8)]
    for n in range(3,9):
        for _ in range(6):
            rows = tuple(corner_row(rng.sample(range(1,n+1),3),rng.randrange(8))
                         for _ in range(rng.randrange(1,12)))
            examples.append((rows,n))
    atoms = different = printers = 0
    ranks = set()
    for rows,n in examples:
        old = [profile(rows,x) for x in range(1 << n)]
        for preserve in (False,True):
            reprint = OrdinaryRankPrint(rows,names=n,preserve_profile=preserve)
            ranks.add(reprint.rank)
            assert len(reprint.rows) == len(rows)
            assert all(len(row) == len(set(map(abs,row))) == 3 for row in reprint.rows)
            assert not rows or reprint.width == max(3,len(reprint.union) if preserve else reprint.rank)
            assert len(reprint.union) <= 3*reprint.rank
            inverse = set()
            for x,truth in enumerate(old):
                compact,free = reprint.compress(x)
                assert reprint.lift(compact,free) == x
                inverse.add((compact,free))
                short = profile(reprint.rows,compact)
                assert short[0] == truth[0] and reprint.truth_counts(compact) == truth
                if short != truth:
                    assert not preserve
                    different += 1
                atoms += 1
            assert len(inverse) == (1 << reprint.width)*(1 << len(reprint.free))
            if rows and n <= 4:
                compact = rng.randrange(1 << reprint.width)
                x = reprint.lift(compact,0)
                printers += native_scores(rows,x,old[x][0])
                printers += native_scores(reprint.rows,compact,old[x][0])
    assert different and {0,1,2,3} <= ranks
    return atoms,different,printers


def regular_pair(k,d):
    if k <= d+2 or d < 1:
        raise ValueError("need room for distinct cyclic triplets")
    negative,positive = [],[]
    for i in range(k):
        a,b,c = 1+i,1+k+i,1+2*k+i
        negative.append((a,b,c))
        positive.append((a,b,c))
        for offset in range(1,d+1):
            for step in (1,2):
                v,w = 1+k+(i+step)%k,1+2*k+(i+offset+1)%k
                for sv,sw in product((1,-1),repeat=2):
                    negative.append((a if step == 1 else -a,sv*v,sw*w))
                    positive.append((a,sv*v,sw*w))
    return tuple(negative),tuple(positive)


def sharp_rank():
    rng = Random(988)
    checks = []
    for k,d in ((4,1),(5,2),(37,7)):
        no,yes = regular_pair(k,d)
        m = (8*d+1)*k
        assert len(set(no)) == len(set(yes)) == len(no) == len(yes) == m
        assert [tuple(map(abs,row)) for row in yes] == [tuple(map(abs,row)) for row in no]
        degrees = Counter(abs(lit) for row in no for lit in row)
        assert len(degrees) == 3*k and set(degrees.values()) == {8*d+1}
        f,g = OrdinaryRankPrint(no),OrdinaryRankPrint(yes)
        assert f.rank == g.rank == 3*k and f.spectrum.keys() == g.spectrum.keys()
        assert len(f.spectrum) == 7*k+1
        epsilon = Q(1,8)-Q(d*k,m)
        assert f.rank == 24*epsilon*m
        words = list(range(1 << (3*k))) if k == 4 else [0,(1 << (3*k))-1,*(rng.getrandbits(3*k) for _ in range(64))]
        for x in words:
            bad = sum(not any((x >> (j*k+i)) & 1 for j in range(3)) for i in range(k))
            assert profile(no,x)[0] == d*k+bad
            assert profile(yes,x)[0] == 2*d*(k-(x & ((1<<k)-1)).bit_count())+bad
        checks.append((k,d,m,f.rank,len(words)*2))
    return checks


def thermal_checks():
    rng = Random(314)
    results = []
    for t in (Q(1,2),COLD):
        for dec in (False,True):
            local = thermal_table(dec,t)
            h0,h1,h2,h3 = local
            assert h0 < h1 < h2 < h3
            star = parity_star(3)
            reduced = OrdinaryRankPrint(star)
            full_profile = OrdinaryRankPrint(star,preserve_profile=True)
            abs_old = sum(prod(h**v for h,v in zip(local,profile(star,x)))
                          for x in range(1 << reduced.names))*(1 << (1+len(star)))
            scaled = (1 << (len(full_profile.free)+len(star)+1))
            assert abs_old == scaled*sum(prod(h**v for h,v in zip(local,profile(full_profile.rows,y)))
                                       for y in range(1 << full_profile.width))
            old = (h1**3*h3,h0*h2**3)
            new = (h1*h2**2*h3,h0*h1**2*h2)
            assert old[0]*new[1]/(old[1]*new[0]) == (h1/h2)**4
            p = [x/sum(old) for x in old]
            q = [x/sum(new) for x in new]
            rho = sum(a*a/b for a,b in zip(p,q))
            assert rho > 1
            source,proposal = [],[]
            for w in range(1 << reduced.width):
                k = w.bit_count()
                source.append(reduced.thermal_mass(w,local))
                proposal.append(prod(h**v for h,v in zip(local,profile(reduced.rows,w))))
                assert source[-1] == old[0]**(3-k)*old[1]**k
                assert proposal[-1] == new[0]**(3-k)*new[1]**k
            assert sum(a*a/b for a,b in zip(source,proposal))*sum(proposal)/sum(source)**2 == rho**3
            for _ in range(3):
                z,draw = reduced.exact_native(t,dec,rng)
                assert z == abs_old
                bits = {v:draw[v] for v in reduced.used}
                conditional_atom(star,bits,draw,dec,t)
            results.append((dec,t == COLD,reduced.width,full_profile.width))
    padded = OrdinaryRankPrint(parity_star(1),names=7)
    normal,draw = padded.exact_native(Q(1,2),True,rng)
    bare = OrdinaryRankPrint(parity_star(1))
    z,_ = bare.exact_native(Q(1,2),True,rng)
    assert normal == 16*z and set(draw) == set(range(1,8+1+13*4))
    return results


def growing_dimensions():
    rng = Random(892)
    results = []
    for rows in (parity_star(64),even_path(64)):
        reduced = OrdinaryRankPrint(rows)
        exact = OrdinaryRankPrint(rows,preserve_profile=True)
        assert reduced.width == reduced.rank == 64
        for _ in range(16):
            x = rng.getrandbits(reduced.names)
            y,free = reduced.compress(x)
            assert reduced.lift(y,free) == x and reduced.truth_counts(y) == profile(rows,x)
            z,rest = exact.compress(x)
            assert exact.lift(z,rest) == x and profile(exact.rows,z) == profile(rows,x)
        results.append((len(rows),reduced.names,reduced.width,exact.width))
    assert results == [(256,129,64,129),(256,66,64,65)]
    return results


def two_printers_on_even_directions():
    reports = []
    for r in (4,12):
        old = even_path(r)
        triples = [tuple(j+1 for j in range(4) if j != i) for i in range(4)]
        triples.extend((1,2,j) for j in range(5,r+1))
        new = tuple(corner_row(triple,b) for triple in triples for b in range(8) if b.bit_count()%2)
        cols = [sum((v in tri) << i for i,tri in enumerate(triples)) for v in range(1,r+1)]
        solve = coordinate_solver(cols)
        rng = Random(991)
        words = list(range(1<<(r+2))) if r == 4 else [rng.getrandbits(r+2) for _ in range(100)]
        for t in (Q(1,2),COLD):
            for dec in (False,True):
                h0,h1,h2,h3 = hs = thermal_table(dec,t)
                determinant = h2*h2-h1*h3
                expected = 0 if dec else 16*(1-t)**4*(t+1)*(t+3)*(2*t*t+3*t+3)**2
                assert determinant == expected
                for x in words:
                    syndrome = (x^(x>>1)) & ((1<<r)-1)
                    a,b = profile(old,x),profile(new,solve(syndrome))
                    assert a[0] == b[0] == syndrome.bit_count()
                    ratio = prod(w**(j-i) for w,i,j in zip(hs,a,b))
                    assert ratio == (h1*h3/(h2*h2))**(r-2*syndrome.bit_count())
                    if dec:
                        assert ratio == 1
        reports.append((r,len(words)*4))
    return reports


if __name__ == "__main__":
    print("word bijections, changed naive profiles, actual microscopic scores",exhaustive_reprints(),flush=True)
    print("same-scope sharp rank, degrees and checked words",sharp_rank(),flush=True)
    print("rational native counts, full draws and exact moment comparisons",thermal_checks(),flush=True)
    print("growing raw names, exactly ranked reprint and exact-profile reprint",growing_dimensions(),flush=True)
    print("rank-attaining decorated comparator and strict bare determinant",two_printers_on_even_directions(),flush=True)
