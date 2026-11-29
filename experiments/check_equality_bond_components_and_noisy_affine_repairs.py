"""Enumerate the spin/bond law and membership probabilities, then check the genuine rate margins."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, log, log1p, prod
from random import Random

from affine_basis_sampling_after_ferromagnetic_replica_bonds import ReplicaBonds, SoftRow, parity_mask
from ordinary_odds_reads_on_noisy_replica_sat_measurements import LAST
from synthesizing_pauli_clause_updates import parity


def exact_joint():
    sites = list(range(6))
    flips = {1,3}
    endpoints = ((0,1),(1,2),(0,2),(0,1),(3,4))
    edges = [(u,v,int((u in flips)^(v in flips))) for u,v in endpoints]
    chart = ReplicaBonds(sites,edges,LAST)
    rows = [SoftRow(frozenset(s),t,b) for s,t,b in (
        ((0,3),0,1),((1,4),1,24),((2,5),1,1),((0,4,5),0,2))]
    program = chart.program(rows)
    assert program.missing_strength==1
    independent = prod((1+LAST**rows[j].copies)/2 for j in program.basis)
    lam = chart.penalty
    direct = {}
    joint = defaultdict(F)
    rejected_probability = F(0)
    total_fk = F(0)
    checked = 0
    for x in range(1<<len(sites)):
        differences = sum(((x>>u)^(x>>v)^t)&1 for u,v,t in edges)
        wrong = [parity(x & sum(1<<v for v in row.scope))^row.target for row in rows]
        direct[x] = lam**differences * LAST**sum(row.copies*b for row,b in zip(rows,wrong))
    for bits in product((0,1),repeat=len(edges)):
        bonds = [pair for pair,b in zip(endpoints,bits) if b]
        groups = chart.groups(bonds)
        count = len(set(groups.values()))
        fk = (1-lam)**sum(bits)*lam**(len(bits)-sum(bits))*(1<<count)
        total_fk += fk
        proposal_total = F(0)
        for root in range(1<<count):
            x = sum((((root>>j)&1)^chart.phase[v])<<v for v,j in groups.items())
            wrong = [parity(root & parity_mask(row.scope,groups))^row.target^program.offset[j]
                     for j,row in enumerate(rows)]
            proposal = LAST**sum(rows[j].copies*wrong[j] for j in program.basis)/independent/(1<<count)
            proposal_total += proposal
            accept = LAST**sum(rows[j].copies*wrong[j] for j in program.extra)
            assert accept>=LAST**program.missing_strength
            joint[x] += fk*proposal*accept
            rejected_probability += fk*proposal*(1-accept)
            checked += 1
        assert proposal_total==1
    z,total = sum(direct.values()),sum(joint.values())
    assert all(joint[x]/total==direct[x]/z for x in direct)
    assert total+rejected_probability==total_fk
    return checked,len(direct),float(total/total_fk)


def memberships():
    q = F(1,5)
    rng = Random(550132)
    checked = 0
    for n in range(3,9):
        for _ in range(7):
            basis = [rng.getrandbits(n) for _ in range(rng.randrange(1,n))]
            span = {0}
            for v in basis:
                span |= {x^v for x in span}
            k = n-(len(span).bit_length()-1)
            noise = [q**i.bit_count()*(1-q)**(n-i.bit_count()) for i in range(1<<n)]
            for h in range(1<<n):
                assert sum(noise[x^h] for x in span) <= (1-q)**k
                checked += 1
    return checked


def cyclic_duplicate_control():
    n = 60000
    duplicates = 2280
    q = F(1,1025)
    keep = (1-LAST)/(1+LAST)
    conflict = keep**2*2*q*(1-q)
    # Each duplicate pair uses two distinct iid rows. There may be further global conflicts.
    no_pair = (1-conflict)**duplicates
    penalty = float(2*LAST/(1+LAST**2))
    split = 2*expm1(140*n*log1p(penalty**13.5))
    assert float(no_pair)<.013 and split<1e-20
    return n,n+duplicates,float(no_pair),split


def rate_constants():
    w = float(LAST)
    lam = 2*w/(1+w*w)
    q = 1/1025
    minimum = (1.04*.998-.000002)*(1-.00000002)
    excess = .988*minimum-1.002
    charge = -(excess-1e-7)*log1p(-q)
    entropy = lambda z: -z*log(z)-(1-z)*log1p(-z)
    data = 1.041*entropy(1e-6)
    bonds = 2800*entropy(1e-7/2800)
    component_tail = 30*.002/8 - 140*log1p(exp(30)*lam**13.5)
    t = (1-w)/(1+w)
    keep_tail = .988*log(.988/t)+.012*log(.012/(1-t))
    assert charge-data-bonds > .0000049 and component_tail>.00749 and keep_tail>.00098
    return excess,charge,data,bonds,charge-data-bonds


if __name__=="__main__":
    print("Exact FK root comparisons, spin atoms and proposal acceptance",exact_joint())
    print("Affine translate membership comparisons",memberships())
    print("Circular 60-interval control: sites, rows, no-pair-conflict bound and FK split allowance",
          cyclic_duplicate_control())
    print("Excess rank, sign exponent, data and bond repair charges, remaining rate",rate_constants())
