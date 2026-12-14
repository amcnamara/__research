"""Recover the word from the print, then account for the full walk output.

No 2^N Hilbert-space allocation. Uniform signs and work are kept in
the U^3 tests. On the repeated-mask controls the all-history calculation
is a reverse transfer over the two current syndrome bits.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import atan, exp, isqrt, log, sin, sqrt
from random import Random

import numpy as np

from affine_heat_bath_on_received_signed_marks import power_bounds
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


HOT = grid_weight(2777)
COLD = grid_weight(2778)


def cube(energies, site, guard, w):
    # Use a full Householder row loader including unused work directions.
    n = len(energies)
    P = np.eye(n)
    Q = np.zeros_like(P)
    pi = np.array([float(w**e) for e in energies])
    for x in range(n):
        if x & site or not guard(x):
            continue
        y = x | site
        v = np.zeros(n)
        v[x], v[y] = sqrt(pi[y]), -sqrt(pi[x])
        v /= np.linalg.norm(v)
        Q += np.outer(v,v)
        P[x,y] = pi[y]/(pi[x]+pi[y])/2
        P[y,x] = pi[x]/(pi[x]+pi[y])/2
        P[x,x] -= P[x,y]
        P[y,y] -= P[y,x]
    assert np.max(abs(pi[:,None]*P-P.T*pi[None,:])) < 1e-13
    T = np.eye(n*n)
    for i,row in enumerate(P):
        v = np.eye(n)[0] - np.sqrt(row)
        if v@v:
            block = slice(i*n,(i+1)*n)
            T[block,block] -= 2*np.outer(v,v)/(v@v)
    J = np.eye(n*n)[:,::n]
    S = np.eye(n*n).reshape(n,n,n*n).swapaxes(0,1).reshape(n*n,n*n)
    U = (T.T @ S @ T) @ (2*J@J.T-np.eye(n*n))
    answer = (J - np.linalg.matrix_power(U,3)@J)*.5
    assert np.max(abs(answer-J@Q)) < 1e-12
    return J.T@answer


def density_controls():
    # Bit 1 is the leaf. The other bit also has a field row.
    tests = branches = 0
    for sense,field,source in product((0,1),repeat=3):
        E = [(sense ^ (x&1) ^ (x>>1)) + (field ^ (x>>1)) for x in range(4)]
        leaf = cube(E,1,lambda _:True,COLD)
        read = cube(E,1,lambda x:bool(x&2),COLD)
        old = cube(E,1,lambda x:x>>1==source,COLD)
        new = cube(E,1,lambda x:x>>1!=source,COLD)
        guard = cube(E,2,lambda x:x&1==0,COLD)
        tests += 5
        hot = np.sqrt([float(HOT**e) for e in E])
        hot /= np.linalg.norm(hot)
        mass = leaf@np.outer(hot,hot)@leaf
        assert abs(np.trace(mass)-angle()[0]) < 2e-14
        readop = read if source else np.eye(4)-read
        branch = readop@mass@readop
        assert abs(np.trace(branch)-np.trace(old@mass)) < 1e-14
        assert np.max(abs(branch-np.trace(branch)*old)) < 1e-14
        init = np.trace(branch)
        # Do not normalize between successful and failed projections.
        for begin,dest in ((old,guard),(guard,new)):
            q = np.trace(begin@dest)
            a = np.eye(4)-begin
            b = np.eye(4)-dest
            start = branch
            total = np.zeros((4,4))
            for k in range(1,22):
                total += dest@start@dest
                missed = b@start@b
                start = begin@missed@begin+a@missed@a
                expected = 1-(1-q)*(1-2*q*(1-q))**(k-1)
                assert abs(np.trace(total)/init - expected) < 2e-9
                branches += 1
            branch = total
            init = np.trace(branch)
        assert np.max(abs(branch-new*np.trace(branch))) < 1e-14
    print("full U cubed loaders, unnormalized retry masses",tests,branches)


def angle():
    s = 1 << 160
    lower = isqrt((HOT*COLD*s*s)//1)
    denom = (1+HOT)*(1+COLD)
    a = (HOT+COLD-2*F(lower+1,s))/denom
    b = (HOT+COLD-2*F(lower,s))/denom
    assert F(1,10**8) < a < b < F(102,10**10)
    return (float(a),float((HOT+COLD)/denom))


def mesh():
    beta = log(float(HOT/COLD))
    for n in (1,2,63,2048):
        old = atan(sqrt(float(HOT)))
        even,odd = 1.,0.
        path = 1.
        for j in range(1,n+1):
            new = atan(sqrt(float(HOT)*exp(-beta*j/n)))
            p = sin(old-new)**2
            even,odd = even*(1-p)+odd*p, even*p+odd*(1-p)
            if j<n:
                path *= 1-p
            else:
                path *= p
            old = new
        assert abs(even+odd-1) < 1e-12
        assert odd > angle()[0]/(3*n) and path > 1e-9/n**2
        if n==1:
            assert abs(odd-angle()[0]) < 1e-14
        print("grid steps, last-minus only, all odd histories",n,path,odd)
    # One-site transition lower bound and polynomial cap coefficient.
    assert COLD > F(1,50)
    assert F(1,50)**129/4 > F(1,2**740)


def printed(decorated):
    stars = []
    for j in range(68):
        slots = []
        for i in range(30):
            a,b = 2*i+1,2*i+2
            if j == 67 and b==60:
                b = 61
            slots.extend((a, b if i==16+j%3 else -b))
        stars.append((j,slots))
    raw = ordinary_rows(stars)
    gen = Random(81130+decorated)
    packets = print_native(raw,decorated)[2]
    hidden,_ = transformed([r for packet in packets for r in packet],gen)
    source,kind,mapping = recover_printed_junctions(hidden)
    assert kind==decorated
    checks = SignedFourChecks(source)
    names = {v:j for j,v in enumerate(checks.sites)}
    masks = [sum(1 << names[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    target = odd_target(checks.model.rows,checks.pivots)
    _,keep = near_square_sample(masks,len(names),gen)
    records = [(masks[i],target>>i&1) for i in keep]
    assert len(names)==61 and len(records)==64
    (A,k),(B,times) = Counter(records).most_common()
    assert k==63 and times==1
    leaf,omitted = B[0]&~A[0], A[0]&~B[0]
    assert leaf.bit_count()==omitted.bit_count()==1
    # The current public receiver uses only signed exterior pairs in
    # the recovered unhidden scope and the numbered site correspondence.
    votes = defaultdict(Counter)
    for p,a,c in source:
        key = tuple(sorted((abs(a),abs(c))))
        votes[key][1^(a<0)^(c<0)] += 1
    graph = defaultdict(list)
    for (i,j),v in votes.items():
        bit,count = v.most_common(1)[0]
        assert 2*count>sum(v.values())
        graph[i].append((j,bit))
        graph[j].append((i,bit))
    assignment = {}
    for i in names:
        if i in assignment:
            continue
        assignment[i] = 0
        todo = [i]
        while todo:
            j = todo.pop()
            for h,b in graph[j]:
                if h not in assignment:
                    assignment[h] = b^assignment[j]
                    todo.append(h)
                assert assignment[h]==b^assignment[j]
    answer = sum(assignment[v]<<i for v,i in names.items())
    assert all((r&answer).bit_count()%2 == bit for r,bit in records)
    result = []
    for x in (answer,answer^leaf):
        old = optimal_word(source,{v:x>>i&1 for v,i in names.items()})
        score = literal_score(source,old)
        full = _physical_word(hidden,source,kind,mapping,old,score)
        assert score==literal_score(hidden,full)==0
        result.append(score)
    print("numbered printed clauses, roles, losses",len(hidden),k,times,result)
    return A[0],B[0],omitted,leaf,source,names,answer

def stop_table(A,B,omitted,leaf,source,names,answer):
    # Compress identical unordered banks directly on the received chart.
    banks = defaultdict(lambda:[[],[]])
    for p,x,y in source:
        banks[abs(p)][int(p<0)].append(tuple(sorted((x,y))))
    sig = Counter(tuple(sorted(tuple(sorted(row)) for row in v)) for v in banks.values())
    assert sorted(sig.values()) == [1,22,22,23]
    by_edge = defaultdict(list)
    for j,pair in enumerate(sig):
        for side,bank in enumerate(pair):
            for x,y in bank:
                i,k = names[abs(x)],names[abs(y)]
                by_edge[(1<<i)|(1<<k)].append((2*j+side,i,k,x<0,y<0))
    groups = []
    for pair in by_edge:
        for j,block in enumerate(groups):
            if pair&block:
                groups[j] |= pair
                break
        else:
            groups.append(pair)
    groups.sort(key=lambda e:(e.bit_count(),-(len(by_edge.get(e,[])))))
    assert sum(groups)==(1<<61)-1 and len(groups)==30
    # Direct hot orientation at readout.
    hist = Counter({(0,0,(0,)*8):1})
    for group in groups:
        local = Counter()
        sites = [i for i in range(61) if group>>i & 1]
        for values in product((0,1),repeat=len(sites)):
            x = sum(v<<i for i,v in zip(sites,values))
            delta = (x^answer)&group
            count = [0]*8
            for pair,rows in by_edge.items():
                if pair & group:
                    assert pair&group==pair
                    for idx,i,k,s,t in rows:
                        count[idx] += int((x>>i&1)==s and (x>>k&1)==t)
            local[parity(A&delta),parity(B&delta),tuple(count)] += 1
        nxt = Counter()
        for (a,b,t),v in hist.items():
            for (c,d,z),u in local.items():
                nxt[a^c,b^d,tuple(x+y for x,y in zip(z,t))] += u*v
        hist = nxt
    out = Counter()
    for (a,b,t),v in hist.items():
        score = sum(n*min(t[2*i:2*i+2]) for i,n in enumerate(sig.values()))
        out[a,b,score] += v
    assert sum(out.values()) == 1 << 61
    assert all(sum(v for (a,b,_),v in out.items() if (a,b)==i)==1<<59
               for i in product((0,1),repeat=2))
    return out


# Intervals on huge powers have relative bookkeeping well below one in 10^40.
BITS = 896
BASE = 1 << BITS


@lru_cache(None)
def joint_bounds(t, cap):
    assert 0 < t < 1
    lo,hi = power_bounds(1 - 2*t*(1-t), cap-1, BITS)
    # Lower bound rounds the success down, upper bound up.
    return BASE + (-hi*(1-t)//1), BASE - (lo*(1-t)//1)


def all_branches(A,B,omitted,leaf,source,names,answer,damaged,cap):
    # The two current syndromes suffice. Reversing the overwrite order
    # sums the accepted trace on every incoming data word.
    def energy(a,b):
        return (63-damaged if a else damaged)+b
    dpc = {(0,0):(BASE,BASE)}
    for i in reversed(range(61)):
        if leaf>>i&1:
            continue
        nxt = defaultdict(lambda:[0,0])
        for (a,b),(l,h) in dpc.items():
            nxt[a,b][0] += l
            nxt[a,b][1] += h
            c,d = 1-a,b^(B>>i & 1)
            wt = COLD**energy(a,b)
            other = COLD**energy(c,d)
            # Enter the same bridge, then measure the new leaf direction.
            enter = COLD**(1-d)/(1+COLD)*wt/(wt+other)
            leave = COLD**(1-b)/(1+COLD)*other/(wt+other)
            el,eh = joint_bounds(enter,cap)
            ll,lh = joint_bounds(leave,cap)
            nxt[c,d][0] += (l*el*ll) >> (2*BITS)
            nxt[c,d][1] += -((-h*eh*lh) >> (2*BITS))
        dpc = nxt
    assert len(dpc)==4
    z = (1 << 59)*(HOT**damaged+HOT**(63-damaged))
    out = tuple(sum(v[j]*HOT**energy(a,0) for (a,b),v in dpc.items())/(z*BASE) for j in range(2))
    assert 0 <= out[0] <= out[1] <= 1 and out[1]-out[0] < F(1,10**40)
    return out


def numbered_test(decorated):
    job = printed(decorated)
    hist = stop_table(*job)
    for damaged in (0,31):
        total = stopped = F(0)
        for (a,b,cost),count in hist.items():
            mass = count*HOT**((63-damaged if a else damaged)+b)
            total += mass
            if 32*cost < 3*2040:
                stopped += mass
        assert F(47,100) < stopped/total < F(48,100)
        print("flips, direct hot pass",damaged,float(stopped/total))
        for cap in (1,10**6,1<<400):
            lo,hi = all_branches(*job,damaged,cap)
            if cap == 1<<400:
                assert lo > 1-F(1,10**25)
            elif cap==1 or damaged==0:
                assert hi < F(2,10**18)
            else:
                assert lo > 1-F(1,10**9)
            print("retry cap, retained after trigger, unconditional",cap if cap<10**9 else "2^400",
                  float(lo), float(lo)*angle()[0])


if __name__ == "__main__":
    print("coherent and dephased single-step triggers", *angle())
    mesh()
    density_controls()
    for d in (False,True):
        numbered_test(d)
