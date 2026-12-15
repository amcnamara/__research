"""Integer certificate for pin 1 on the 42-element twisted three-shore graph.

The only imported graph facts are the public generator and its row order.
No assumption on how a solution of any linear program was found.
"""
from itertools import combinations
from math import gcd

from forcing_every_surviving_triple_in_the_twisted_colouring import triples, tests, tile

MASS = 384988884
# In the indicated order the following positive sum is -MASS times total mass.
TERMS = (
    (3,33,161672832072), (4,15,117358936469), (4,30,295295914401),
    (4,59,91315531608), (5,35,147492822972), (5,113,72926463936),
    (5,115,279413984055), (5,123,1396027956), (6,119,82925052),
    (7,13,973798320), (7,36,1417034544), (7,51,376566372),
    (7,117,1154011800), (8,16,7827988020), (8,33,939150600),
    (8,67,60305280), (9,54,371272608), (9,59,9388586412),
    (9,66,8222171928), (9,83,2639840700), (9,90,231946596),
    (11,28,1607980668), (11,36,1090531848), (11,61,11563977024),
    (11,96,547896636), (11,105,747838980), (11,125,580283760),
    (12,35,407127672), (12,113,747838980), (13,15,832689144),
    (13,28,924463008), (13,36,3133630572), (13,40,2093162400),
    (13,73,6491897316), (13,94,1029062328), (13,101,968757048),
    (13,116,7140381996), (14,33,1009263252), (14,121,1571976252),
    (15,28,6930858882), (15,33,144007482534), (15,61,2571507954),
    (15,69,57646579710), (15,78,1686951420), (15,92,153505632),
    (15,110,872781336), (16,23,9375117480), (16,26,6019340832),
    (16,52,81034966482), (16,56,7348303212), (16,60,85446594270),
    (16,79,94002661854), (16,96,31604415228), (16,108,5435959560),
    (18,51,81740043042), (19,37,984007416), (19,59,321713085012),
    (20,28,100963819578), (20,36,119524524), (21,40,659608404),
    (21,51,389566464), (21,117,1477521696), (22,30,1491621740),
    (23,28,3000264972), (23,50,27601308), (23,59,29855738652),
    (23,61,4163144928), (23,80,2445330384), (23,94,783562896),
    (23,98,2113430460), (23,113,971007324), (25,44,625998036),
    (25,59,14014452648), (25,80,610082340), (26,28,37883664),
    (26,35,82925052), (26,51,1505546952), (26,59,27748643328),
    (26,61,817016592), (26,74,1485137292), (26,113,1492546860),
    (27,47,390147996), (28,35,25007516682), (28,41,47049759168),
    (28,54,1168699392), (28,61,167569233234), (28,73,152621144376),
    (28,78,1876458792), (28,81,28616786010), (29,30,142841288712),
    (30,40,7005171245), (30,49,475788824), (30,51,9167441022),
    (30,53,650625435), (30,58,82829371291), (30,59,970092898124),
    (30,63,16772700), (30,77,134983045637), (30,78,3358454148),
    (30,81,2656992665), (30,107,1100026284), (30,111,8689171137),
    (30,125,12253766810), (33,36,43967700), (33,59,470755784862),
    (33,79,3055629108), (35,64,2500290072), (35,90,324202620),
    (35,97,2304022140), (35,98,5422299624), (36,59,11830552440),
    (36,60,1396954524), (36,83,4532971140), (36,94,3880153260),
    (37,40,6534921132), (37,62,3781953936), (39,99,1736789364),
    (39,117,71271108846), (40,100,26085960288), (41,64,547896636),
    (41,101,5459313396), (41,105,420860412), (42,67,1814860716),
    (44,47,141701359530), (44,56,2524606752), (44,66,91584720354),
    (44,96,7488956448), (45,59,799965805236), (45,64,702221292),
    (45,98,2795955636), (45,104,4253466114), (45,108,93029832),
    (45,125,10450404156), (47,50,6713784), (47,51,5877590724),
    (47,94,3101242428), (48,55,903158004), (48,121,34214544),
    (49,70,389566464), (49,80,211273692), (49,111,971007324),
    (50,56,367181892), (52,59,61963644396), (52,61,47832878412),
    (52,74,9688323936), (52,125,10598030028), (53,113,57693742896),
    (54,63,911549292), (54,106,1466066040), (56,59,420860412),
    (56,74,516864468), (59,66,17025330840), (59,81,79586157618),
    (59,96,45250204104), (59,104,286528038792), (59,111,595283228946),
    (59,125,235587358074), (60,94,1801724316), (60,110,241277568),
    (61,73,3706357800), (61,90,1024079616), (61,119,148732319700),
    (63,121,1716596028), (65,67,1657751040), (65,73,1378294104),
    (65,108,144619776), (65,117,1948413852), (67,113,77924899230),
    (67,115,1060488252), (67,119,2039951016), (69,73,14476329024),
    (69,123,9202936074), (70,79,8730711372), (70,90,144619776),
    (70,117,70476832272), (71,116,148698918312), (73,99,72777440136),
    (73,121,2533891920), (74,79,7716837312), (74,90,2068518564),
    (74,96,3428655576), (74,100,89607795504), (74,106,2810374872),
    (74,117,159524826144), (75,116,134537202810), (77,113,14997868560),
    (79,94,4298165124), (79,98,2596055868), (80,106,376566372),
    (80,117,2039951016), (81,104,2639840700), (83,94,1667420280),
    (83,113,17078467164), (83,117,13272454656), (90,94,1114837116),
    (94,96,2910501108), (94,110,307517036), (94,123,1995983316),
    (95,99,2010237348), (95,110,2074365608), (95,116,100559153250),
    (95,117,8636256492), (96,104,2785985748), (96,108,673399944),
    (97,113,210430206), (98,117,214861200), (99,124,18769613790),
    (101,117,220731785148), (104,110,521539536), (113,117,170015905116),
    (113,124,79082712252), (116,123,552385896), (117,121,2448488064),
    (121,125,2391231360),
)


def vector(entries):
    r = {}
    for i,a in entries:
        r[i] = r.get(i,0) + a
    return {i:a for i,a in r.items() if a}


def subtract(row, v, ratio):
    for i,b in v.items():
        t = row.get(i,0) - ratio*b
        if t:
            row[i] = t
        else:
            row.pop(i,None)


class Equalities:
    """Fraction-free substitution over the rationals. Reduce the entire row."""
    def __init__(self):
        self.piv = {}

    def reduce(self, r):
        while (keys := self.piv.keys() & r.keys()):
            p = min(keys)
            step = self.piv[p]
            d = gcd(abs(r[p]),abs(step[p]))
            scale, coeff = step[p]//d, r[p]//d
            if scale != 1:
                r = {i:a*scale for i,a in r.items()}
            subtract(r,step,coeff)
        return r

    def add(self, r):
        r = self.reduce(r)
        if r:
            d = gcd(*r.values())
            self.piv[min(r)] = {i:a//d for i,a in r.items()}


def certify(T):
    from fractions import Fraction
    from math import lcm
    R = tests(T)
    n = len(T)
    first = Equalities()
    for row in R:
        first.add({**{i:1 for i in row}, n:-1})
    first.add({1:1,n:-1})
    # An exact-one row with a chosen member has all other marginals zero.
    dead = {i for row in R if 1 in row for i in row if i != 1}
    for i in dead:
        first.add({i:1})
    assert len(dead)==6

    # Express every coordinate and the mass as linear forms in the free ones.
    coordinates = {}
    for i in reversed(range(n+1)):
        if i not in first.piv:
            coordinates[i]={i:Fraction(1)}
            continue
        line = first.piv[i]
        out = {}
        for j,t in line.items():
            if i!=j:
                subtract(out,coordinates[j],Fraction(t,line[i]))
        coordinates[i]=out
    d = lcm(*(a.denominator for row in coordinates.values() for a in row.values()))
    forms = {i:{j:int(a*d) for j,a in row.items()} for i,row in coordinates.items()}

    def pair(i,j):
        return vector(((min(u,v),max(u,v)),a*b) for u,a in forms[i].items()
                      for v,b in forms[j].items())

    # Symmetric bilinear evaluations on two first-order forms. Remove the
    # d^2 scaling only implicitly, shared by every equation and conclusion.
    constraints = Equalities()
    for i in range(n):
        r = pair(i,i)
        subtract(r,pair(i,n),1)
        constraints.add(r)
    for row in R:
        for i,j in combinations(row,2):
            constraints.add(pair(i,j))
    K = n+1-len(first.piv)
    assert (K, K*(K+1)//2-len(constraints.piv)) == (25,216)

    goal = {k:MASS*v for k,v in pair(n,n).items()}
    assert MASS>0 and len({(i,j) for i,j,c in TERMS})==len(TERMS)==214
    for i,j,c in TERMS:
        assert 0<=i<=j<n and c>0 and i not in dead and j not in dead
        assert i==j or not any(i in row and j in row for row in R)
        subtract(goal,pair(i,j),-c)
    assert not constraints.reduce(goal)
    print("binary pin", sorted(dead), "first",K,"symmetric",216)
    print("exclusion",len(TERMS),min(c for _,_,c in TERMS),MASS)


def project_boundary(T):
    # Each old vertex-color row is the signed sum of three port rows
    # minus two inner rows. The retained edge-color rows are unchanged.
    R=tests(T)
    U,_=tile(T)
    n=len(T)
    for side in (0,1):
        for i in range(42):
            a,c=divmod(i,3)
            rows = [(side*210+3*(5*a+2+j)+c,1) for j in range(3)]
            rows.extend(((1-side)*210+3*(5*a+r)+c,-1) for r in range(2))
            assert sum(k for _,k in rows)==1
            assert vector((x,k) for v,k in rows for x in U[v]) == {
                z:1 for z in R[42*side+i]}
    assert U[420:462]==R[84:]
    print("boundary",len(U),n)


if __name__ == "__main__":
    T=triples()
    certify(T)
    project_boundary(T)
