"""Recover one genuine affine reading from small odd syndrome support.

A row is u*v + a with u,v homogeneous and a affine. Bits 0..n-1 are
variables, bit n is the constant. The reference evaluation field below
is for the finite tests. Increase it or repeat as in the proof for a
growing instance. No queries to satisfying assignments.
"""
from itertools import combinations
from random import Random


ORDER = 65535
LOG = [0]*(ORDER+1)
EXP = []
power = 1
for j in range(ORDER):
    EXP.append(power)
    LOG[power] = j
    power <<= 1
    if power >> 16:
        power ^= 0x1100B
assert power == 1 and len(set(EXP)) == ORDER
EXP += EXP


def mul(a,b):
    return EXP[LOG[a]+LOG[b]] if a and b else 0


def bits(v):
    while v:
        one = v & -v
        yield one.bit_length()-1
        v ^= one


def one_point(n,rows):
    """Parity of the affine system row=1 for every row."""
    basis = {}
    for v in rows:
        v ^= 1 << n
        while v & ((1 << n)-1):
            col = v & -v
            if col not in basis:
                basis[col] = v
                break
            v ^= basis[col]
        else:
            if v:
                return 0
    return int(len(basis)==n)


def moment(n,rows,q):
    """Parity of q(x) times the product of the supplied binary rows."""
    excess = 2*len(rows)+1-n
    total = 0
    for j in range(min(len(rows),excess)+1):
        for exceptions in combinations(range(len(rows)),j):
            linear = [q]
            for i,(u,v,a) in enumerate(rows):
                if i in exceptions:
                    linear.append(a)
                else:
                    linear.extend((u,v))
            total ^= one_point(n,linear)
    return total


def det(M):
    """Field determinant. Row interchanges have sign one here."""
    d = 1
    for i in range(len(M)):
        r = next((j for j in range(i,len(M)) if M[j][i]),None)
        if r is None:
            return 0
        M[i], M[r] = M[r], M[i]
        p = M[i][i]
        d = mul(d,p)
        for j in range(i+1,len(M)):
            a = M[j][i]
            if a:
                c = EXP[ORDER+LOG[a]-LOG[p]]
                for h in range(i+1,len(M)):
                    M[j][h] ^= mul(c,M[i][h])
    return d


def sum_minors(n,rows,z,skip=(),mandatory=()):
    """Minor summation with mandatory singleton columns by bordering."""
    if any(not v for v in mandatory):
        return 0
    size = n+len(mandatory)
    M = [[0]*size for _ in range(size)]
    for j, (a,b,_) in enumerate(rows):
        if z[j] and j not in skip:
            for i in bits(a):
                for k in bits(b):
                    M[i][k] ^= z[j]
                    M[k][i] ^= z[j]
    for j,v in enumerate(mandatory,n):
        for i in bits(v):
            M[i][j] = M[j][i] = 1
    d = det(M)
    return EXP[(LOG[d]*32768)%ORDER] if d else 0


def leading(n,rows,q,z):
    """Sum the degree n/2 mask moments, evaluated at z, without listing masks."""
    result = sum_minors(n,rows,z) if q.bit_count() & 1 else 0
    linear = q & ((1<<n)-1)
    if not linear:
        return result
    # Repetitions at two slots in one row contribute its diagonal u AND v.
    near = [[] for _ in range(n)]
    for i,(u,v,a) in enumerate(rows):
        if not z[i]:
            continue
        extra = (a ^ (u & v)) & ((1<<n)-1)
        if extra:
            result ^= mul(z[i],sum_minors(n,rows,z,(i,),(linear,extra)))
        for j in bits(u|v):
            partner = (v if u>>j & 1 else 0) ^ (u if v>>j & 1 else 0)
            if partner:
                near[j].append((i,partner))
    # Two different rows repeated at column j supply their opposite factors.
    for j,rows_j in enumerate(near):
        for (i,v),(h,w) in combinations(rows_j,2):
            extra = sum_minors(n,rows,z,(i,h),(linear,1<<j,v,w))
            result ^= mul(mul(z[i],z[h]),extra)
    return result


class Flat:
    def __init__(self,offset,columns,m):
        self.columns = tuple(columns)
        r = len(columns)
        self.forms = [sum((u>>j & 1)<<i for i,u in enumerate((*columns,offset)))
                      for j in range(m)]
        self.zero = one_point(r,[v ^ (1<<r) for v in self.forms])

    def leading(self,z):
        r = len(self.columns)
        gram = [[0]*r for _ in range(r)]
        for i,u in enumerate(self.columns):
            for j,v in enumerate(self.columns):
                for k in bits(u & v):
                    gram[i][j] ^= z[k]
        return det(gram)

    def moment(self,chosen):
        return one_point(len(self.columns),[self.forms[i] for i in chosen])


class Peel:
    def __init__(self,n,rows,q,rng):
        assert n>=2 and not n%2
        assert 0<=q<2<<n
        assert all(0<=u<1<<n and 0<=v<1<<n and 0<=a<2<<n for u,v,a in rows)
        self.n,self.rows,self.q,self.rng=n,rows,q,rng
        self.flats = []
        self.calls = 0

    def coefficient(self,indices):
        v = moment(self.n,[self.rows[i] for i in indices],self.q)
        for F in self.flats:
            v ^= F.moment(indices)
        return v

    def evaluate(self,z):
        self.calls += 1
        y = leading(self.n,self.rows,self.q,z)
        for F in self.flats:
            y ^= F.leading(z)
        return y

    def exists(self,available):
        z = [0]*len(self.rows)
        for i in available:
            z[i] = self.rng.randrange(ORDER+1)
        return self.evaluate(z)!=0

    def pivot(self):
        I = set(range(len(self.rows)))
        r = self.n//2
        if len(I)<r or not self.exists(I):
            return None
        for j in range(len(self.rows)):
            if len(I)==r:
                break
            if self.exists(I-{j}):
                I.remove(j)
        if len(I)!=r or not self.coefficient(I):
            raise ArithmeticError("inconsistent leading support")
        return I

    def peel(self,I):
        def vector(A):
            return sum(self.coefficient(A|{j}) << j for j in range(len(self.rows)))
        offset = vector(I)
        cols = []
        for i in sorted(I):
            col = vector(I-{i})
            assert all((col>>j & 1)==(j==i) for j in I)
            offset ^= col
            cols.append(col)
        self.flats.append(Flat(offset,cols,len(self.rows)))

    def run(self):
        result = 0
        for _ in range(self.n//2+1):
            I = self.pivot()
            if I is None:
                return result
            self.peel(I)
            result ^= self.flats[-1].zero
        return result


def recover(n,rows,q,seed=1878):
    reader = Peel(n,rows,q,Random(seed))
    try:
        return reader.run()
    except ArithmeticError:
        return None
