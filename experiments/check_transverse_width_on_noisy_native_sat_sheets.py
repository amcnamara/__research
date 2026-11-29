"""Test the hidden-slice parity bound and the two rectangular native thermal printers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, exp, log
from random import Random

import networkx as nx

from check_quadratic_sign_questions_on_noisy_cold_prefixes import noisy_profile, reference_probe
from check_regular_cold_queries_and_long_plane_spin_pairs import hidden_geometry, truncated_box
from synthesizing_pauli_clause_updates import parity
from transverse_observations_on_noisy_signed_star_sheets import (
    clean_path_reads, predict_with_repeated_path, repetition_overlap,
)


def exact_genie(length):
    # Two vertices per slice, two top wire observations and one bottom wire observation per cut.
    columns = [(2*j, 2*j+1) for j in range(length+1)]
    edges = columns + [edge for j in range(length) for edge in
                       ((2*j,2*j+2), (2*j,2*j+2), (2*j+1,2*j+3))]
    q = F(1, 4)
    masses = [3**(len(edges)-e.bit_count()) for e in range(1 << len(edges))]
    raw, revealed = Counter(), Counter()
    for word in range(1 << (2*len(columns))):
        labels = sum((((word >> a) ^ (word >> b)) & 1) << j for j,(a,b) in enumerate(edges))
        rel = labels & ((1 << len(columns))-1)
        target = 1-2*((word ^ (word >> (2*length))) & 1)
        for errors, mass in enumerate(masses):
            y = labels ^ errors
            raw[y] += target*mass
            revealed[rel,y] += target*mass
    total = (1 << (2*len(columns)))*4**len(edges)
    full = F(sum(map(abs,raw.values())),total)
    genie = F(sum(map(abs,revealed.values())),total)
    assert full < genie == (1-repetition_overlap(3,q))**length
    return length, full, genie


def adaptive_posterior():
    # Exact Bayesian updating after each branch-dependent read of one of three increments.
    q, length, total = F(1, 4), 3, 7
    leaves = 0
    def visit(history, unnormalized, queried):
        nonlocal leaves
        if len(history) == total:
            signed = sum((1-2*parity(x))*v for x,v in enumerate(unnormalized))/sum(unnormalized)
            means = []
            for j in range(length):
                reports = [bit for bit, index in zip(history,queried,strict=True) if index == j]
                a = 3**(len(reports)-sum(reports))
                b = 3**sum(reports)
                means.append(F(a-b,a+b))
            assert signed == means[0]*means[1]*means[2]
            assert abs(signed) <= exp(-length*3**(-total/length))
            leaves += 1
            return
        j = (len(history)+2*sum(history)) % length
        for bit in (0,1):
            posterior = [v*(q if ((x >> j) & 1) != bit else 1-q) for x,v in enumerate(unnormalized)]
            visit(history+[bit],posterior,queried+[j])
    visit([], [F(1)]*(1 << length), [])
    return leaves


def geometry(length, width):
    graph, mark, _, defects = truncated_box(length,width,1)
    coord = nx.get_node_attributes(graph,"grid")
    crosses = [0]*length
    for a,b in graph.edges:
        u,v = coord[a],coord[b]
        if u[0] != v[0]:
            assert abs(u[0]-v[0]) == 1 and tuple(sorted((a,b))) not in defects
            crosses[min(u[0],v[0])] += 1
    assert set(crosses) == {2*(width+1)} and not list(nx.bridges(graph))
    planar, embedding = nx.check_planarity(graph)
    assert planar
    seen, dual_ends = set(), defaultdict(list)
    perimeters = []
    for a in graph:
        for b in graph[a]:
            if (a,b) in seen:
                continue
            face = embedding.traverse_face(a,b,seen)
            fid = len(perimeters)
            perimeters.append(len(face))
            for u,v in zip(face,face[1:]+face[:1],strict=True):
                dual_ends[tuple(sorted((u,v)))].append(fid)
            projected = [coord[v] for v in face]
            assert all(max(p[j] for p in projected)-min(p[j] for p in projected) <= 2 for j in range(3))
    assert max(perimeters) <= 14 and all(len(set(fs)) == 2 for fs in dual_ends.values())
    incident = [f for e in defects for f in dual_ends[e]]
    assert len(set(incident)) == len(incident)
    return len(graph), crosses[0], nx.shortest_path_length(graph,*mark)


def budgets():
    x, a, b = F(301,10**6), F(64,1025), (32768+F(1,32))/1025
    assert 14**2*a**9*b < x*x
    small = 80*x*x*(4-3*x)/(1-x)**2
    assert small < F(3,10**5) and float(x) < exp(-8)
    for length in (100,10**6,10**18):
        width = 12+ceil(log(length+2)/4)
        start = max(2,(width-1)//2)
        tail = 10*(length+width+3)*x**start/(1-x)
        assert small+tail < F(3,10**5)
    q = F(1,1025)
    return float(small), [(w, float(repetition_overlap(18*(w+1),q))) for w in (1,2,4)]


def physical(rng, decorated, length, width, repeats):
    instance = hidden_geometry(rng,decorated,truncated_box(length,width))
    reader, active, query, masks, groups = instance
    query, base_bit = reference_probe(reader,active,query,groups)
    gauge = rng.getrandbits(len(reader.checks.sites))
    training = [masks[i] for i in active]
    clean = [((reader.target >> i) & 1) ^ parity(masks[i] & gauge) for i in active]
    actual = base_bit ^ parity(masks[query] & gauge)
    path = clean_path_reads(training,masks[query])
    assert sum(clean[i] for i in path) % 2 == actual
    reads = 0
    def read(address):
        nonlocal reads
        reads += 1
        return clean[address] ^ (rng.randrange(1025) == 0)
    predicted, budget = predict_with_repeated_path(training,masks[query],read)
    assert budget == reads and predicted == actual
    printed, observations, errors, bit, wrong, score = noisy_profile(rng,instance,repeats)
    assert observations == repeats*len(training) and score == 0
    return printed, len(training), errors, bit, wrong, len(path), budget, score


if __name__ == "__main__":
    rng = Random(402311)
    print("Exact full and genie parity correlations and adaptive posteriors",
          [exact_genie(i) for i in (1,2)], adaptive_posterior(), flush=True)
    print("Rectangular geometry, transverse counts and marked distances",
          [geometry(l,w) for l,w in ((1,1),(3,1),(3,2),(5,1),(8,6),(12,9))], flush=True)
    print("Local contour sum and exact single-cut overlaps at 1/1025 noise", budgets(), flush=True)
    for length, width, repeats in ((5,1,1),(3,2,2)):
        for decorated in (False,True):
            print("Length/width/repeats, printed clauses, incoming rows, flips, mark, thermal error, path/read cost, loss",
                  (length,width,repeats), physical(rng,decorated,length,width,repeats), flush=True)
