"""Controls for the affine graph agreement bound, with the same real pair.

The small layout is for gate and fiber tests. Its graph and short parity
checks do not have the rigidity properties of the large family.
"""
from itertools import combinations, product
from random import Random
from sys import argv

from repairing_the_helpers_after_changing_an_old_pad import Banks, bit, loss, ternary
from ranks_of_the_quadratic_checks_up_to_a_first_failure import rank


def all_planes():
    """Check the subspace test on every 4 by 4 derivative, singular included."""
    planes = sorted({tuple(sorted([a,b,a^b])) for a,b in combinations(range(1,16),2)})
    assert len(planes) == 35
    seen = [0]*5
    forced = [0]*3
    for cols in product(range(16),repeat=4):
        A = [0]
        for c in cols:
            A += [x ^ c for x in A]
        d = min(rank(cols), rank(c ^ (1 << i) for i,c in enumerate(cols)))
        seen[d] += 1
        scores = []
        for P in planes:
            a,b,_ = P
            scores.append(rank((a,b,A[a],A[b]))-2)
            if scores[-1] == 2:
                break
        k = max(scores)
        assert k*2 >= d
        forced[k] += 1
    assert seen[0] == forced[0] == 2
    print("planes, ranks of distance to scalars, largest leakage",len(planes),seen,forced)


def affine_fit(h,k):
    """Allow all affine predictions of all h*k products jointly."""
    d = h+k
    N = 1 << d
    forms = [sum((i & x).bit_count()%2 << x for x in range(N)) for i in range(N)]
    forms += [v ^ ((1 << N)-1) for v in forms]
    outputs = [forms[1<<i] & forms[1<<(h+j)] for i in range(h) for j in range(k)]
    masks = [(1 << N)-1]
    for out in outputs:
        good = [((1 << N)-1) ^ out ^ v for v in forms]
        masks = [a & b for a in masks for b in good]
    best = max(v.bit_count() for v in masks)
    assert best == (1 << h)+(1 << k)-1
    print("free bits, joint affine choices, best simultaneous fit",d,len(masks),best,N)


class Small(Banks):
    def __init__(self):
        self.groups = [(5+2*i,6+2*i) for i in range(12)]
        self.independent = self.count = 28
        self.rows = [c for j in (1,-2,-3,4) for c in ternary((j,),self.count)]
        for j in range(5,self.count+1):
            self.rows += ternary((2,-j), self.count)
        self.ops = []
        self.partial, self.full, self.free = {}, {}, set()
        for p in (0,6):
            for a,b in ((p,p+3),(p+3,p)):
                source = [x for g in self.groups[a:a+3] for x in g]
                # One short parity per endpoint group member. Not a good code.
                for m in range(2):
                    terms = source[m::2]+[1+m,3+m]
                    d = terms[0]
                    for x in terms[1:]:
                        d = self.make("xor",d,x)
                    mask = self.groups[b][m]
                    for i,c in enumerate((self.make("xor",d,mask),mask)):
                        v = self.make("and", c, self.groups[b+1][m])
                        self.make("and",v,self.groups[b+2][i])
        for a in range(12):
            for j in range(3):
                b = 6+(a+j)%6 if a<6 else (a+1+j)%6
                if j==2 and a%4==1:
                    self.free.add((a,b))
                elif j==2 and a%4==3:
                    self.full[a,b] = [self.make("and",x,y)
                                      for x in self.groups[a] for y in self.groups[b]]
                else:
                    x = self.groups[a][j] if j<2 else self.make("xor",*self.groups[a])
                    self.partial[a,b] = (1<<j if j<2 else 3,
                                         [self.make("and",x,y) for y in self.groups[b]])
        E = list(self.partial)+list(self.full)+list(self.free)
        assert len(E)==len(set(tuple(sorted(e)) for e in E))==36
        assert all(len(set(map(abs,C)))==3 for C in self.rows)

    def fibers(self):
        rng = Random(15171)
        kinds = [0]*4
        def free_group(a):
            return [1 << (x-1) for x in self.groups[a]]

        def affine(names):
            x = rng.getrandbits(self.independent)
            first = self.complete(x)
            S = [(x,first)]
            for name in names:
                change = self.complete(x^name)^first
                S += [(t^name,w^change) for t,w in S]
            assert all(self.complete(y)==actual for y,actual in S)
            return len(S)

        for _ in range(30):
            for a in range(12):
                kinds[0] += affine(free_group(a))
            for a,b in self.free:
                kinds[1] += affine(free_group(a)+free_group(b))
            for (a,b),(key,_) in self.partial.items():
                u,v = free_group(a)
                step = {1:v,2:u,3:u^v}[key]
                kinds[2] += affine([step]+free_group(b))
            # Permitted product edge: two free bits expose a genuine mixed term.
            for (a,b),out in self.full.items():
                x = rng.getrandbits(self.independent)
                for j,(s,t) in enumerate(product(free_group(a),free_group(b))):
                    mixed = self.complete(x)^self.complete(x^s)^self.complete(x^t)^self.complete(x^s^t)
                    assert bit(mixed,out[j])==1
                    kinds[3] += 1
        print("full-word affine fibers by type and forbidden mixed terms",kinds)

    def repair(self):
        rng = Random(44)
        assert loss(self.rows,self.complete(9))==0
        count = 0
        for i in range(5,self.independent+1):
            step = 1 << (i-1)
            for _ in range(32):
                for w in (rng.getrandbits(self.count),
                          self.complete(rng.getrandbits(self.independent))):
                    y = self.correct(w,step)
                    assert self.correct(y,step)==w
                    assert self.syndromes(y)==self.syndromes(w)
                    assert loss(self.rows,y)-loss(self.rows,w)==(1-bit(w,2))*(1-2*bit(w,i))
                    count += 1
        print("old sites, clauses, degree-two involutions",self.count,len(self.rows),count)


if __name__ == "__main__":
    all_planes()
    affine_fit(1,2)
    affine_fit(2,2)
    b = Small()
    b.fibers()
    b.repair()
    p,q = (b.physical(i,"--full" in argv) for i in (0,1))
    assert p ^ q == 1
