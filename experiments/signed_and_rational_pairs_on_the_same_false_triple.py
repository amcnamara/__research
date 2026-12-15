"""Exact witnesses, including a signed integer table vanishing on the rational zeros."""
import a_false_colour_with_nonnegative_symmetric_pairs as old
from a_false_colour_with_nonnegative_symmetric_pairs import graphs,cuts
from forcing_every_surviving_triple_in_the_twisted_colouring import tests,covers
from itertools import combinations
from sympy import Matrix,zeros
import networkx as nx
import z3


def core():
    R = (tuple(range(13)),(4,7,6,1,2,3,8,0,9,11,5,12,10),
         (12,6,11,10,8,1,4,2,7,0,9,3,5))
    codes = (5,7,5,7,7,5,7,7,5,5,5,5,5,
             5,5,15,15,7,5,21,11,11,11,15,7,15,
             21,7,15,7,21,7,7,19,7,5,5,19,11)
    return [(3*j+c,3*R[t][j]+(codes[13*t+j]//3**(2-c))%3,13*t+j)
            for t in range(3) for j in range(13) for c in range(3)]


DEAD = {0,2,40,60,79,106}


UPPER = (
    (28527,12150,3509,9832,9978,14532,6463,9629,12620,1044,19977,1605,5272,15357,6127,13752,5460,5936,14325,7443,3498,9513,28527,),
    (30210,0,5667,13249,16803,851,4577,16626,890,22672,11707,8389,15672,14538,17878,15987,5497,7845,8487,11649,13251,30210,),
    (15408,6239,7206,588,6402,1993,8749,1123,11159,2220,2073,3728,4350,7071,0,6988,1194,1830,3456,582,15408,),
    (22845,0,11682,3687,14662,929,4498,10714,6124,6311,12114,8574,11865,5295,9348,5781,7203,2754,9456,22845,),
    (21825,6156,6162,539,11808,849,18048,7404,2778,8355,8049,9486,5592,5634,6084,5622,4878,576,21825,),
    (29529,0,9828,8661,6132,13986,6027,3996,15159,9540,13104,12492,7776,16146,8964,5454,16200,29529,),
    (12690,2542,8559,0,12690,582,1745,820,2327,4304,648,3510,582,2661,3465,582,12690,),
    (20061,0,4530,6317,5310,6690,11181,4614,8742,4152,8154,6966,8100,1863,7236,20061,),
    (27648,2921,20777,5927,6378,2518,16245,11619,11610,9180,5400,5346,5832,13527,27648,),
    (8037,0,1320,2714,1257,6194,3294,582,6183,2916,1530,585,2961,8037,),
    (39798,14706,1745,14538,15717,14166,14040,4104,7896,11805,11025,9054,39798,),
    (17010,0,3936,13074,0,11064,1410,2556,5508,5670,5427,17010,),
    (13644,8675,4969,13644,2943,8964,3834,576,4617,6426,13644,),
    (25002,0,21066,4698,5157,11268,7452,6111,6840,25002,),
    (26154,4969,13389,11016,7803,3195,6705,11511,26154,),
    (28596,5271,11524,11652,4728,5196,11262,28596,),
    (20817,0,4536,5346,5346,14904,20817,),
    (19440,8343,567,2754,7128,19440,),
    (22437,0,2646,9558,22437,),
    (14013,0,6507,14013,),
    (15552,0,15552,),
    (22518,22518,),
    (65529,),
)

SIGNED = (
    (-1,0,-1,0,0,0,0,0,-2,0,0,0,-1,0,-1,0,1,-2,0,0,0,-1,-1,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0,0,0,1,1,),
    (0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,-1,1,-1,1,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,0,0,2,-1,-1,2,0,0,2,0,0,0,1,1,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,0,0,1,0,-1,2,0,0,0,1,1,),
    (0,0,0,0,1,-1,0,0,0,0,0,),
    (0,0,0,0,0,1,-1,1,-1,0,),
    (1,0,0,1,-1,1,-1,2,1,),
    (0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,),
    (1,-1,1,-1,2,1,),
    (0,0,0,0,0,),
    (0,0,0,0,),
    (0,0,0,),
    (1,1,),
    (1,),
)

SIGNED48 = (
    (0,0,0,-1,0,0,0,1,-1,-1,0,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,-1,0,0,0,1,-1,-1,0,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,0,0,0,1,0,0,0,0,0,1,0,0,1,1,-1,0,0,-1,1,0,1,0,1,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (0,0,0,0,1,0,0,0,0,0,0,1,-1,-1,0,0,0,0,0,0,0,),
    (1,0,0,-1,0,0,1,0,0,1,0,0,1,0,1,-1,0,1,0,1,),
    (0,0,1,0,0,0,0,0,0,1,-1,-1,0,-1,1,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,0,0,),
    (0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,0,0,1,1,-1,0,0,-1,1,0,1,0,1,),
    (0,0,0,0,0,0,0,1,-1,0,0,0,0,),
    (0,0,0,0,0,0,0,0,0,0,0,0,),
    (1,1,-1,0,0,0,0,0,1,0,1,),
    (1,0,0,0,1,0,0,1,0,1,),
    (-1,-1,0,-1,0,0,-1,0,-1,),
    (0,0,-1,0,0,0,0,0,),
    (0,0,0,0,0,0,0,),
    (0,0,0,0,0,0,),
    (0,0,0,0,0,),
    (0,0,0,0,),
    (1,0,1,),
    (0,0,),
    (1,),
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


def table(R,upper,mass,expand=extension):
    n = len(R)
    X,F = expand(R)
    d = len(F)
    assert len(upper)==d
    U = zeros(d)
    for i,row in enumerate(upper):
        assert len(row)==d-i
        for j,a in enumerate(row,i):
            U[i,j]=U[j,i]=a
    M = X*U*X.T
    assert M.shape==(n+1,n+1) and M==M.T and M[-1,-1]==mass
    assert all(t.is_Integer for t in M)
    assert M.row(1)==M.row(n)
    for i in range(n+1):
        assert M[i,i]==M[i,n]
        assert all(sum(M[i,j] for j in J)==M[i,n] for J in R)
    assert all(M[i,j]==0 for J in R for i,j in combinations(J,2))
    return M


def signed(R,M,upper,expand):
    Z = table(R,upper,1,expand)
    assert all(x or not t for x,t in zip(M,Z))
    print("signed symmetric",len(R),min(Z),max(Z))


def conditionals(R,M):
    live = set(range(len(R)))-DEAD
    assert live=={j for j in range(len(R)) if M[j,j]>0}
    solver = z3.Solver()
    X = [z3.Int(f"v{i}") for i in range(len(R))]
    solver.add(*[sum(X[i] for i in J)==1 for J in R])
    for j in sorted(live):
        zero = [i for i in range(len(R)) if M[i,j]==0]
        assert solver.check(X[j]==1,*[X[i]==0 for i in zero])==z3.sat
        sol = solver.model()
        z = [sol[x].as_long() for x in X]
        assert z[j]==z[1]==1 and all(sum(z[i] for i in J)==1 for J in R)
        assert all((M[i,j] or z[i]==0) and
                   (M[i,j]!=M[j,j] or z[i]==1) for i in range(len(R)))
    print("conditional integer vectors",len(live))


def check():
    T = core()
    R = tests(T)
    assert covers(R)==(6,0,6)
    for G in graphs(T):
        t = cuts(G)
        assert t==(len(G),len(G),0) and nx.node_connectivity(G)==3
        print("cuts",t)
    M = table(R,UPPER,65529)
    assert min(M)==0 and sum(a!=0 for a in M[:-1,:-1])==11485
    print("symmetric pairs",len(R),M[-1,-1],11485)
    signed(R,M,SIGNED,extension)
    conditionals(R,M)
    R = tests(old.instance())
    signed(R,old.pairs(R),SIGNED48,old.extension)


if __name__=="__main__":
    check()
