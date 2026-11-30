"""Check a genuine physical conditional sum, blind order recovery, and a growing excess-rank control."""

from fractions import Fraction as F
from itertools import combinations
from math import exp, log
from random import Random

from first_physical_sat_meter_on_repeated_circular_sixty_intervals import (
    dual_rows, logical_meter, recover_circular_scopes,
)
from normalized_sat_parities_from_replica_cluster_characters import BipartiteCluster, ReplicaReader
from ordinary_odds_reads_on_noisy_replica_sat_measurements import LAST, tilted_probability
from synthesizing_pauli_clause_updates import parity


def circular_table(n,width,rng,repeated):
    return [[rng.randrange(2) for _ in range(1+int(j in repeated))] for j in range(n)]


def small_enumeration():
    rng = Random(546)
    count = 0
    for n,width in ((7,2),(9,4),(11,4)):
        signs = circular_table(n,width,rng,set(range(0,n,4)))
        masks = [sum(1<<((j+k)%n) for k in range(width)) for j in range(n)]
        atoms = [LAST**sum(parity(x&mask)^b for mask,bank in zip(masks,signs) for b in bank)
                 for x in range(1<<n)]
        z = sum(atoms)
        for terminals in combinations(range(n),2):
            mask = sum(1<<i for i in terminals)
            dual = dual_rows(n,terminals,width)
            check = 0
            for bit,scope in zip(dual,masks):
                if bit:
                    check ^= scope
            assert check==mask
            direct = sum(w for x,w in enumerate(atoms) if parity(x&mask))/z
            assert abs(logical_meter(signs,terminals,width)-direct)<F(1,10**20)
            count += 1
    return count


def renamed_circle():
    rng = Random(481733)
    n = 241
    sites = rng.sample(range(10000),n)
    signs = circular_table(n,60,rng,set(range(10,20)))
    records = [(tuple(sites[(i+k)%n] for k in range(60)),b) for i,row in enumerate(signs) for b in row]
    rng.shuffle(records)
    names,decoded = recover_circular_scopes(records)
    for _ in range(50):
        terms = rng.sample(range(n),60)
        positions = {name:i for i,name in enumerate(names)}
        other = [positions[sites[j]] for j in terms]
        assert abs(logical_meter(signs,terms)-logical_meter(decoded,other))<F(1,10**20)
    return len(records)


def full_replica_sum():
    rng = Random(50091)
    n = 61
    width = 60
    signs = circular_table(n,width,rng,{0,17,34})
    penalty = 2*LAST/(1+LAST**2)
    groups = [tuple(range(80*j,80*j+80)) for j in range(n)]
    flipped = {v for group in groups for v in group if rng.randrange(2)}
    clusters = [BipartiteCluster(g[:40],g[40:],flipped & set(g),penalty) for g in groups]
    used = [0]*n
    factors = []
    for i,bank in enumerate(signs):
        for b in bank:
            scope = []
            for k in range(width):
                j = (i+k)%n
                scope.append(groups[j][used[j]])
                used[j] += 1
            factors.append((frozenset(scope),b^(len(set(scope)&flipped)%2),LAST))
    assert max(used)<64 and len({f[0] for f in factors})==len(factors)
    exact = ReplicaReader(clusters)
    values = []
    for omitted in (0,1,18):
        marks = set(range(n))-{omitted}
        physical = {groups[j][65] for j in marks}
        p = exact.read(factors,physical,bits=105)
        if len(physical&flipped)%2:
            p = 1-p
        expected = logical_meter(signs,marks)
        assert abs(p-expected)<F(2,10**13)
        for j in (-2,-1,0,1,2):
            assert abs(tilted_probability(p,LAST**(-j))-tilted_probability(expected,LAST**(-j))) < F(11,10**9)
        values.append(float(p))
    return len(factors),len(factors)-n+1,values


def growing_excess():
    n = 60001
    rng = Random(172333)
    duplicated = set(range(0,2280))
    # Draw the two received targets separately at the genuine flip rate, after fixing the clean signing.
    signs = []
    for i in range(n):
        clean = int(rng.randrange(5)==0)
        signs.append([clean^int(rng.randrange(1025)==0) for _ in range(1+int(i in duplicated))])
    root = set(range(1,60))
    candidates = [root|{0},root|{60},root|{900},set(range(30))|set(range(60,90))]
    values = [float(logical_meter(signs,scope)) for scope in candidates]
    a = 13.5*log((1+float(LAST)**2)/(2*float(LAST)))-2*log(1/float(LAST))
    port = exp(-a)/(1-40**2*exp(-a))
    t = float((1-LAST**2)/(1+LAST**2))
    error = 3*t**1000000+240000060*port+1e-20
    assert error < 1.62e-13 and error/float(LAST**2)<1.07e-8
    return n,sum(map(len,signs)),sum(map(len,signs))-(n-1),values,port,error


if __name__=="__main__":
    print("Independent full-word comparisons and renamed complete signed records",small_enumeration(),renamed_circle(),flush=True)
    print("Growing circle: names, physically distinct rows, logical excess, predictions and bounds",growing_excess(),flush=True)
    print("Complete K(40,40) physical sum: row count, nullity and signed meter probabilities",full_replica_sum(),flush=True)
