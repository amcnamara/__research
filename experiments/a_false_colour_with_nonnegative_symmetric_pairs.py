"""Exact pair and singleton certificates in a core with only trivial three-edge cuts."""
from sympy import Matrix, zeros

from forcing_every_surviving_triple_in_the_twisted_colouring import (
    certify, covers, tests)
from collections import defaultdict
import networkx as nx
from visible_sharing import kernel_basis


from itertools import combinations, product


RIGHT = (tuple(range(16)),
         (2,12,8,9,11,7,5,13,15,14,4,3,1,6,0,10),
         (8,7,15,11,9,1,3,5,13,10,2,6,14,12,4,0))
CODES = (7,5,7,5,5,5,7,7,7,7,7,5,5,7,5,5,
         5,5,21,7,7,15,15,11,15,11,15,5,15,11,5,19,
         15,5,19,15,15,19,11,19,5,19,5,15,11,15,15,7)


def instance():
    return [(3*j+c,3*RIGHT[t][j]+(CODES[16*t+j]//3**(2-c))%3,16*t+j)
            for t,j,c in product(range(3),range(16),range(3))]


DEAD = {0,2,6,49,56,92,97,142}
# Upper triangle in the increasing free-column order below.
UPPER = (
    (158904,30816,111014,58408,11964,82080,37352,98496,33600,57912,67836,40032,63504,46010,68516,23064,82642,0,92808,62544,74382,78876,0,6790,107338,68198,158904,),
    (140364,121974,81024,20352,60264,31620,56700,29628,101268,6792,18144,37440,64062,22020,7482,98454,87732,44532,37296,17280,45504,17556,12012,93144,45786,140364,),
    (281266,61229,42227,98712,43957,49812,168252,160310,65342,68544,115128,121907,93597,0,166138,20031,122508,108327,81966,92196,89072,0,201616,80781,281266,),
    (180900,0,41088,44766,17016,55308,92586,81526,0,85620,71194,53616,49386,85812,58218,106386,45702,40086,78528,40962,54021,60775,89304,180900,),
    (134790,43044,43456,70806,42564,52280,30440,0,92550,6777,51834,13584,100848,68058,27948,65076,7116,33810,61754,72195,42227,85776,134790,),
    (212436,0,58356,59076,28968,142848,19908,74268,49350,82728,28212,168840,19512,68796,59112,74808,37620,59820,32100,159894,106416,212436,),
    (140040,5832,100008,43052,40668,25920,100008,15998,117144,21348,74016,52200,61272,79488,36432,111756,17280,65124,43210,97848,140040,),
    (150048,0,55380,29292,26640,104472,23004,80568,14184,110592,51552,47304,73872,42768,66384,6768,65736,77208,93384,150048,),
    (210168,100836,58836,41904,41616,74232,91368,27504,140544,50256,81648,79272,74952,73440,87120,36228,167154,119088,210168,),
    (200232,0,22176,43524,105158,13392,33084,108172,69768,97956,58620,27156,46548,87480,44860,125084,76428,200232,),
    (190296,6732,110844,49398,87768,23130,131472,44028,54828,67962,83784,63504,74952,29818,127652,110160,190296,),
    (68544,0,0,68544,0,68544,0,41904,0,68544,31320,28512,0,68544,0,68544,),
    (227448,115128,112320,0,112320,121392,52056,180504,13464,123012,58320,98856,69192,168048,227448,),
    (161352,0,0,46224,6792,75708,115128,12096,59076,43602,0,101952,55728,161352,),
    (217224,0,217224,103680,61776,65376,118368,117072,67824,98856,118368,148680,217224,),
    (69552,0,6696,48816,13680,28512,21438,15318,27360,42192,69552,69552,),
    (339624,130464,120528,65376,130464,107136,140832,98856,213696,148680,339624,),
    (146016,0,47088,34560,68544,59616,82890,56262,119232,146016,),
    (215136,62496,65520,99144,55584,36564,112758,55080,215136,),
    (194184,0,102384,33048,65376,69408,134784,194184,),
    (158976,68256,60048,0,158976,78336,158976,),
    (188352,0,42102,93672,107568,188352,),
    (168912,44254,111414,67392,168912,),
    (126216,0,126216,126216,),
    (311616,147744,311616,),
    (273960,273960,),
    (524304,),
)


def extension(rows):
    # Choose a rational basis of independent rows of the pair table.
    n = len(rows)
    A = [[int(i in r) for i in range(n)]+[-1] for r in rows]
    for j in sorted(DEAD):
        A.append([int(i==j) for i in range(n+1)])
    B,piv = Matrix(A).rref()
    free = sorted(set(range(n+1))-set(piv))
    X = zeros(n+1,len(free))
    for j,i in enumerate(free):
        X[i,j] = 1
        for row,k in enumerate(piv):
            X[k,j] = -B[row,i]
    return X,free


def pairs(rows):
    X,free = extension(rows)
    d = len(free)
    assert d==len(UPPER)==27 and free[-1]==144
    U = zeros(d)
    for i,line in enumerate(UPPER):
        assert len(line)==d-i
        for j,a in enumerate(line,i):
            U[i,j]=U[j,i]=a
    P = X*U*X.T
    mass = P[-1,-1]
    assert mass==524304 and min(P)==0 and all(t.is_Integer for t in P)
    assert P==P.T and P.row(1)==P.row(-1)
    assert {i for i in range(144) if P[i,-1]==0}==DEAD
    for i in range(145):
        assert P[i,i]==P[i,-1]
        for J in rows:
            assert sum(P[i,j] for j in J)==P[i,i]
            for j,k in combinations(J,2):
                assert P[j,k]==0
    assert sum(a!=0 for a in P[:-1,:-1])==16808
    print("nonnegative symmetric pairs",d,mass,len(rows)-len(DEAD),16808)
    return P


def cuts(G):
    assert nx.is_connected(G) and set(dict(G.degree()).values())=={3}
    stars = defaultdict(list)
    for k,(a,b) in enumerate(G.edges()):
        stars[a].append(k)
        stars[b].append(k)
    masks = [sum(1<<j for j in ids) for ids in stars.values()]
    B = kernel_basis(masks,G.number_of_edges())
    C = [sum(((v>>i)&1)<<j for j,v in enumerate(B)) for i in range(G.number_of_edges())]
    if not all(C) or len(set(C))!=len(C):
        return 'small'
    lookup = {v:i for i,v in enumerate(C)}
    hits = {frozenset((u,v,lookup[x^y])) for u,x in enumerate(C)
            for v,y in enumerate(C[:u]) if x^y in lookup}
    return len(hits),len(G),len(hits-{frozenset(V) for V in stars.values()})


def graphs(T):
    H = nx.Graph()
    K = nx.Graph()
    G = nx.Graph()
    for i,(x,y,e) in enumerate(T):
        H.add_edge(x//3,~(y//3))
        K.add_edge(x,~y)
        G.add_edges_from((i,(j,a)) for j,a in enumerate((x,y,e)))
    return H,K,G


def check():
    T = instance()
    R = tests(T)
    for G in graphs(T):
        t = cuts(G)
        assert t==(len(G),len(G),0) and nx.node_connectivity(G)==3
        print("cuts",t)
    assert covers(R)==(38,0,26)
    P = pairs(R)
    live = set(range(len(R)))-DEAD
    seen = set()
    for j,r,z in certify(R,live):
        assert P[j,j]>0 and z[j]==1 and r[j]==1
        seen.add(j)
    assert seen==live
    print("supported integer probes",len(seen),"first edge",38,0,26)


if __name__=="__main__":
    check()
