"""Exact face characters, colors, thresholds and physical modular-profile readout."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

import networkx as nx

from check_imperfect_whole_star_fibers import cyclic_cells
from check_pivots_from_received_row_parities import faces
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from high_girth_tables_for_balanced_pivot_sources import demand_price
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks,native_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import mod_four


def submasks(mask):
    current = mask
    while current:
        yield current
        current = (current-1)&mask
    yield 0


def face(forced,denom=8):
    # One proper three-variable clause leaves seven satisfying right labels.
    domain = 127
    free = domain^forced
    for first in range(128):
        for noise in submasks(free):
            second = first ^ forced ^ noise
            weight = (denom-1)**(free.bit_count()-noise.bit_count())
            yield first,second,weight


def sign(bit):
    return -1 if bit else 1


def fold(x):
    return min(x,127^x),sign(x > (127^x))


def power_sum(law,number):
    mass = [F(1),F(0),F(0),F(0)]
    for _ in range(number):
        mass = [sum(mass[(j-t)%4]*law[t] for t in range(4)) for j in range(4)]
    return mass


def observed(ports,colors,truth):
    values = Counter()
    critical = 0
    even = 0
    even_character = 0
    total = 0
    for first,second,weight in ports:
        a,sa = fold(first)
        b,sb = fold(second)
        total += weight
        values[(sa*colors[a]+sb*colors[b])%4] += weight
        critical += weight*int(sa*truth[a] < 0 and sb*truth[b] < 0)
        even += weight*int(colors[a]%2 == 0)
        if colors[a]%2 == colors[b]%2 == 0:
            even_character += weight*sign((colors[a]+colors[b])%4 == 2)
    return [F(values[t],total) for t in range(4)],F(critical,total),F(even,total),F(even_character,total)


def face_checks(rng):
    # A designated bit of the old clause splits its seven labels four versus three.
    forced = 15
    complement = 127^forced
    laws = [tuple(face(f)) for f in (forced,complement)]
    tested = 0
    r = F(3,4)
    for beta in range(128):
        eigenvalues = []
        for f,ports in zip((forced,complement),laws):
            total = sum(w for _,_,w in ports)
            value = F(sum(w*sign((beta&(a^b)).bit_count()%2) for a,b,w in ports),total)
            assert value == sign((beta&f).bit_count()%2)*r**((beta&(127^f)).bit_count())
            eigenvalues.append(value)
        parity = sign(beta.bit_count()%2)
        assert eigenvalues[0]*eigenvalues[1] == parity*r**beta.bit_count()
        gap = abs(eigenvalues[0]-parity*eigenvalues[1])
        assert gap == abs(r**((beta&forced).bit_count())-r**((beta&complement).bit_count())) <= 1
        tested += 1
    beta1,beta2 = forced,complement | 1
    def soft(x):
        return F(sign((x&beta1).bit_count()%2)+sign((x&beta2).bit_count()%2),2)
    proper_values = []
    for proper in (False,True):
        vals = []
        for ports in laws:
            subset = [(a,b,w) for a,b,w in ports if not proper or fold(a)[0]!=fold(b)[0]]
            vals.append(sum(w*soft(a)*soft(b) for a,b,w in subset)/sum(w for _,_,w in subset))
        assert vals[0]>0>vals[1]
        assert (1-(vals[0]*vals[1])**15)/2 > F(1,2)
        proper_values.append(tuple(vals))
    assert proper_values[0] == (F(37,256),-F(111,1024))
    cases = 0
    for i in range(48):
        colors = {v:rng.choice((0,2) if i%3 == 0 else (1,3) if i%3 == 1 else range(4)) for v in range(64)}
        truth = {v:1 if t == 1 else -1 if t == 3 else rng.choice((-1,1)) for v,t in colors.items()}
        m,q,p,even_mean = zip(*(observed(ports,colors,truth) for ports in laws))
        phi = [mass[0]-mass[2] for mass in m]
        assert p[0] == p[1] and abs(phi[0]-phi[1]) <= 2-p[0]
        assert all(row[1] == row[3] for row in m)
        assert all(qi <= (1-fi+2*p[0])/4 for qi,fi in zip(q,phi))
        delta = 1+prod(phi)**15
        cost = demand_price([q[0]]*15+[q[1]]*15)/30
        assert cost <= F(107,500)*delta
        even_difference = abs(even_mean[0]-even_mean[1])
        odd_sum = abs(4*(q[0]+q[1])-2)
        assert abs(phi[0]-phi[1]) <= 2*(1-p[0])+even_difference
        assert cost <= F(941,10000)*delta+(even_difference+odd_sum)/8
        star = [power_sum(law,15) for law in m]
        target = sum(star[0][j]*star[1][(2-j)%4] for j in range(4))
        second = prod(sum(sign(t%2)*law[t] for t in range(4)) for law in m)**15
        assert target == (1-2*prod(phi)**15+second)/4
        assert cost <= F(107,250)*(1-target)
        cases += 1
    return tested,proper_values,cases


def constants():
    h = F(1,4)-F(comb(30,15),2**32)
    delta = 1-F(7,10)**30
    assert F(171,800) < h < F(107,500)*delta
    assert 5-4*F(7,10)-F(7,10)**2 == F(171,100)
    width = F(1,2)+2*F(107,500)
    # log(6)<1.792 and log(4)<1.387, with five and three counts per pool.
    r1 = 2*(F(19,5000)/width)**2-F(60*1792,1000*3571320)-5*F(501,10**14)
    r2 = 2*F(347,100000)**2-F(60*1387,1000*3571320)-3*F(501,10**14)
    assert r1 > F(3,10**6) and r2 > F(7,10**7)
    assert F(107,250)*F(21,100)+F(19,5000)+F(1,100000)+F(4,2**48) < F(3,32)
    return h,r1,r2


def sharpened_price():
    coefficient = F(941,10000)
    split = F(81,100)
    h = demand_price([F(1,4)]*30)/30
    assert h == F(27065987806868645,288230376151711744)
    assert (3-2*split-split**2)/8 < h < coefficient*(1-split**30)
    assert coefficient*(1+2*split) > F(1,8)
    # The binomial tail product is maximal at equal probabilities with this sum.
    probabilities = [F(i,12) for i in range(13)]
    for n,a,b in product((1,2,5,15),probabilities,probabilities):
        for k in range(1,n+1):
            def tail(p):
                return sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(k,n+1))
            assert tail(a)*tail(b) <= tail((a+b)/2)**2
    variants = 0
    for qs in ((F(1,10),F(1,2),F(3,4),F(1,3)), (F(2,5),F(1,7),F(8,9),F(1,11))):
        mass = {word:prod(q if bit else 1-q for q,bit in zip(qs,word)) for word in product(range(2),repeat=4)}
        price = {word:min(sum(word[:2]),sum(word[2:])) for word in mass}
        mean = sum(mass[w]*price[w] for w in mass)
        var = sum(mass[w]*(price[w]-mean)**2 for w in mass)
        replacement = sum(mass[w]*q*(1-q)*(price[w[:i]+(0,)+w[i+1:]]-price[w[:i]+(1,)+w[i+1:]])**2
                          for i,q in enumerate(qs) for w in mass)
        assert var <= replacement <= len(qs)*F(1,4)
        variants += 1
    displacement = F(3,2000)
    width = F(1,2)+2*coefficient
    assert F(913,10000)**2 > F(1,120)
    variance = (F(913,10000)+coefficient)**2
    rate = displacement**2/(2*(variance+width*displacement/3))
    rate -= F(60*1792,1000*3571320)+5*F(501,10**14)
    assert rate > F(2,10**6)
    assert 2*coefficient*F(49,100)+displacement+F(1,100000)+F(4,2**48) < F(3,32)
    assert 2*coefficient*F(498,1000)+F(1,100000) < F(3,32)
    return h,variants,rate


def modular_elimination(rng):
    checked = 0
    for n in range(1,5):
        for _ in range(40):
            matrix = [[rng.randrange(4) for _ in range(n+1)] for _ in range(rng.randrange(1,7))]
            answer = mod_four(matrix,n)
            def legal(word):
                return all(sum(a*b for a,b in zip(row[:-1],word))%4 == row[-1] for row in matrix)
            possible = any(legal(word) for word in product(range(4),repeat=n))
            assert (answer is not None)==possible and (answer is None or legal(answer))
            checked += 1
    return checked


def inconsistent_two_face_target():
    all_faces = faces()
    tables = [all_faces[1,0,f] for f in (1,2)]
    first = min(a for a,_ in tables[0])
    edges = []
    for table in tables:
        neighbors = sorted(b for a,b in table if a == first)
        b,c = next((b,c) for b,c in combinations(neighbors,2) if (b,c) in table)
        edges.append([(u,v,sign(table[u,v][0])) for u,v in ((first,b),(b,c),(c,first))])
    names = sorted({(v,i) for group in edges for a,b,_ in group for v in (a,b) for i in range(5)})
    index = {v:i for i,v in enumerate(names)}
    equations = []
    for (a,b,s),(c,d,t) in product(*edges):
        for i,j,k,l in permutations(range(5),4):
            for f,g in product((-1,1),repeat=2):
                row = [0]*len(names)
                for name,coefficient in (((a,i),f),((b,j),f*s),((c,k),g),((d,l),g*t)):
                    row[index[name]] += coefficient
                equations.append(row+[2])
    assert mod_four(equations,len(names)) is None
    return len(equations),len(names)


def omission_source():
    # Omit each of 61 sites once. Two designated sites meet in an opposite pair
    # whenever both are present. Complement each whole exterior star for exact quotas.
    sites = list(range(123,184))
    rows = []
    for i in range(61):
        bank = [v for j,v in enumerate(sites) if j!=i]
        for reverse in range(2):
            p = 2*i+1+reverse
            epsilon = sign(reverse)
            for j,(a,b) in enumerate(zip(bank[::2],bank[1::2])):
                direction = epsilon*sign((i+3*j)%5 < 2)
                rows.append((p if j<15 else -p,direction*a,(-direction if j<15 else direction)*b))
    checks = SignedFourChecks(rows)
    colors = dict.fromkeys(sites,1)
    colors[sites[0]]=colors[sites[1]]=0
    target = checks.profile(colors)
    assert sum(t != 2 for t in target.values()) == 4
    recovered = checks.realize(target)
    assert recovered is not None and sum(t%2 == 0 for t in recovered.values()) == 2
    costs = set()
    for shift in (0,2):
        preimage = {v:(t+shift)%4 for v,t in colors.items()}
        assert checks.profile(preimage)==target
        for first,second in product(range(2),repeat=2):
            cost,_=checks.round_word(preimage,fill={sites[0]:first,sites[1]:second})
            costs.add(cost)
    assert max(costs)<3*len(rows)/32
    return rows,target,sorted(costs)


def printers(rng):
    good,target,costs = omission_source()
    # Each base edge has two copies. Exchange one equally signed endpoint
    # across sheets on a cycle, retaining every local signed occurrence.
    base = cyclic_cells(61,14)
    stride = max(abs(v) for row in base for v in row)
    bad = []
    for sheet in range(2):
        for i,row in enumerate(base):
            bad.append(tuple((1 if v>0 else -1)*(abs(v)+stride*(sheet^int(i==0 and j==1)))
                             for j,v in enumerate(row)))
    incidence = nx.Graph()
    incidence.add_edges_from((abs(p),abs(v)) for p,a,b in bad for v in (a,b))
    assert nx.is_connected(incidence)
    assert Counter(tuple((1 if v>0 else -1)*((abs(v)-1)%stride+1) for v in row)
                   for row in bad) == Counter({r:2*n for r,n in Counter(base).items()})
    adverse = SignedFourChecks(bad)
    colors = dict.fromkeys(adverse.sites,1)
    assert set(adverse.profile(colors).values()) == {2}
    baseline,word = adverse.round_word(colors)
    assert baseline == 28*61 and 32*baseline > 3*len(bad)
    outputs = []
    for decorated in (False,True):
        source = [r for block in print_native(good,decorated)[2] for r in block]
        hidden,names = transformed(source,rng)
        result,cost,even = native_word(hidden,{abs(names[p]):t for p,t in target.items()})
        assert literal_score(hidden,result) == cost and even == 2 and cost in costs
        subset = {abs(names[p]):2 for p,t in target.items() if t == 2}
        partial,partial_cost,_ = native_word(hidden,subset,partial=True)
        assert literal_score(hidden,partial) == partial_cost and 32*partial_cost > 3*len(good)
        raw = [r for block in print_native(bad,decorated)[2] for r in block]
        hostile,labels = transformed(raw,rng)
        rows,kind,mapping = recover_printed_junctions(hostile)
        renamed = {abs(labels[v]):bit ^ int(labels[v]<0) for v,bit in word.items()}
        actual = _physical_word(hostile,rows,kind,mapping,renamed,baseline)
        assert literal_score(hostile,actual) == baseline
        outputs.append((len(hidden),cost,partial_cost,len(hostile),baseline))
    return costs,outputs


if __name__ == "__main__":
    rng = Random(39481)
    print("Actual even and odd eigenvalues, opposite kernel means and mixed-color star laws",face_checks(rng),flush=True)
    print("Finite balance threshold and fixed-quota exponents",constants(),flush=True)
    print("Opposite-bank cap and 49 percent verifier rounding",sharpened_price(),flush=True)
    print("Mod-four elimination versus all candidate words",modular_elimination(rng),flush=True)
    print("Exact unrestricted target on the complete signed triangle pair",inconsistent_two_face_target(),flush=True)
    print("All compatible omission words and connected two-sheet signed-printer controls",printers(rng),flush=True)
