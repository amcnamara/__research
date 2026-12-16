"""An ordinary two-tape reader, with its true header and its whole clock.

This calibrates the lookup and code on small inner programs, not a
compilation of the general sampler verifier. The independent execute()
reads the actual initial address of the deterministic table program.
No polynomial-size loop traverses the enormous stationary tail. We
evaluate its contribution to the extended stream by digit summation.
"""

from functools import lru_cache
from random import Random

from check_frozen_column_after_last_address import execute, field, parse, program, put
from check_coverage_of_an_unordered_clock_sampler import M

BLANK = 2
TABLE = [
    # state, read symbols, next state, work write, input and work moves
    (0,0,2,0,2,1,0), (0,1,2,0,2,1,0), (0,2,2,3,2,-1,0),
    (3,1,2,3,2,-1,0), (3,0,2,4,2,-1,0), (4,1,2,5,2,-1,0),
    (5,0,2,5,1,-1,1), (5,1,2,6,2,-1,-1),
    (6,0,1,6,1,-1,-1), (6,1,1,6,1,-1,-1),
    (6,0,2,2,2,0,0), (6,1,2,1,2,0,0),
]


def encode():
    out = "1101110"  # two tapes and three state bits
    for s, x, y, r, z, d, e in TABLE:
        out += put(s,3)+put(x,2)+put(y,2)+put(r,3)+put(x,2)+put(z,2)+put(d+1,2)+put(e+1,2)
    return out


def reader(raw):
    assert raw.startswith("1101110") and len(raw)%18 == 7
    edges = {}
    for i in range(7,len(raw),18):
        a = raw[i:i+18]
        s,x,y,r,b,z,d,e = [int(a[l:h],2) for l,h in
                           ((0,3),(3,5),(5,7),(7,10),(10,12),(12,14),(14,16),(16,18))]
        assert (s,x,y) not in edges and b == x
        edges[s,x,y] = (r,z,d-1,e-1)
    return edges


HEAD = field(encode()) + field("10")
CLOCK = reader(encode())


class Run:
    """Two ordinary records agree when both scanned cells and last visits agree."""

    def __init__(self, head, payload, t, j, n):
        self.head = head
        self.payload = payload
        self.N = n
        assert n >= len(payload) + len(head)
        self.start = n - len(payload)
        self.T = (n+2)**2
        self.j = j
        self.c = n+t+3
        self.read = self.c+2*j+1
        self.bit = self.symbol(2*n-self.read)
        self.width = self.T.bit_length()
        self.span = self.width+2
        self.padded = 1 << (7*self.span-1).bit_length()
        assert self.read+1 < self.T

    def symbol(self, pos):
        if pos == self.N:
            return BLANK
        assert 0 <= pos < self.N
        if pos < len(self.head):
            return int(self.head[pos])
        if pos < self.start:
            return 0
        return int(self.payload[pos-self.start])

    def record(self, r):
        # Fields: state, input position, work position, scanned input,
        # scanned work, previous input time, previous work time.
        n, c, j, end = self.N, self.c, self.j, self.read
        assert 0 <= r <= self.T
        if r <= n:
            return (0,r,0,self.symbol(r),2,-1,r-1)
        x = 2*n-r
        if r < c:
            return (3+(r==c-1),x,0,self.symbol(x),2,x,r-1)
        if r <= c+j:
            return (5,x,r-c,self.symbol(x),2,x,r-1 if r==c else -1)
        if r <= end:
            return (6,x,end-1-r,self.symbol(x),2 if r==end else 1,
                    x,-1 if r==end else c+end-1-r)
        return (2-self.bit,2*n-end,-1,self.bit,2,r-1,r-1)

    def simulate(self):
        # Stop only at the real clock or absorbing states. The only skips
        # are the constant right-moving transition and then the held halt.
        state, x, y, work, lastwork = 0, 0, 0, {}, {}
        assert CLOCK[0,0,2] == CLOCK[0,1,2] == (0,2,1,0)
        n = self.N
        x = n
        lastwork[0] = n-1
        r = n
        while state not in (1,2) and r < self.T:
            inp, buf = self.symbol(x), work.get(y,2)
            # Input positions now strictly decrease until the halt.
            assert x == 2*n-r
            assert self.record(r) == (state,x,y,inp,buf,-1 if x==n else x,lastwork.get(y,-1))
            lastwork[y] = r
            state, work[y], dx, dy = CLOCK[state,inp,buf]
            x += dx
            y += dy
            r += 1
        assert r == self.read+1
        assert state in (1,2)
        assert self.T > r > self.N+2
        assert self.record(self.T) == (state,x,y,self.symbol(x),work.get(y,2),self.T-1,self.T-1)
        return state == 1

    def parts(self):
        """Disjoint per-field pieces [lo,hi) -> slope*time + offset."""
        n, c, j, end, stop = self.N, self.c, self.j, self.read, self.T+1
        yield from [
            (0,n+1,c-1,0,3), (0,c-1,c,0,4), (0,c,c+j+1,0,5),
            (0,c+j+1,end+1,0,6), (0,end+1,stop,0,2-self.bit),
            (1,0,n+1,1,0), (1,n+1,end+1,-1,2*n), (1,end+1,stop,0,2*n-end),
            (2,c,c+j+1,1,-c), (2,c+j+1,end+1,-1,end-1), (2,end+1,stop,0,-1),
            (3,n,n+1,0,2), (3,end+1,stop,0,self.bit),
            (4,0,c+j+1,0,2), (4,c+j+1,end,0,1), (4,end,stop,0,2),
            (5,0,n+1,0,-1), (5,n+1,end+1,-1,2*n), (5,end+1,stop,1,-1),
            (6,0,c+1,1,-1), (6,c+1,c+j+1,0,-1),
            (6,c+j+1,end,-1,c+end-1), (6,end,end+1,0,-1), (6,end+1,stop,1,-1),
        ]
        for a, raw in ((0,self.head),(self.start,self.payload)):
            for i, bit in enumerate(raw, a):
                if bit == '1':
                    yield (3,i,i+1,0,1)
                    t = 2*n-i
                    if n < t <= end:
                        yield (3,t,t+1,0,1)


@lru_cache(None)
def power_basis(z):
    # Lagrange weights on {0,1} for the little-endian digits.
    values = [1]
    for v in z:
        values = [int(M[a,v^1]) for a in values]+[int(M[a,v]) for a in values]
    return tuple(values)


def evaluate(run, u, z):
    """Evaluate the extension without reading the whole exponential tape."""
    assert len(u) == run.width and len(z) == run.padded.bit_length()-1
    h = power_basis(z)
    result = 0
    for col, lo, hi, slope, offset in run.parts():
        if lo >= hi:
            continue
        v = h[col*run.span:(col+1)*run.span]
        if hi == lo+1 and slope == 0 and offset >= 0 and offset.bit_count() <= 1:
            if offset == 0:
                continue
            w = 1
            for i, p in enumerate(u):
                w = int(M[w,p^1^((lo>>i)&1)])
            result ^= int(M[w,v[offset.bit_length()-1]])
            continue
        # Carry and two borrow bits. Each state stores a weight sum and
        # the weighted XOR of the output positions already consumed.
        acc = {(0,0,0):(1,0)}
        for j in range(run.span):
            more = {}
            for (carry,below,upper), (w,score) in acc.items():
                choices = ((0,u[j]^1),(1,u[j])) if j<len(u) else ((0,1),)
                for bit, factor in choices:
                    if not factor:
                        continue
                    val = slope*bit + carry + ((offset>>j)&1)
                    key = (val//2, (bit+below-((lo>>j)&1))//2,
                           (bit+upper-((hi>>j)&1))//2)
                    a,b = more.get(key,(0,0))
                    if val&1:
                        amount = score ^ int(M[w,v[j]])
                    else:
                        amount = score
                    more[key] = (a^int(M[w,factor]), b^int(M[amount,factor]))
            acc = more
        for (_, below, upper), (_, score) in acc.items():
            if below == 0 and upper == -1:
                result ^= score
    return result


def brute(run, u, z):
    result = 0
    basis = power_basis(z)
    for t,w in enumerate(power_basis(u)[:run.T+1]):
        for j, value in enumerate(run.record(t)):
            for r in range(run.span):
                if (value>>r)&1:
                    result ^= int(M[w,basis[j*run.span+r]])
    return result


def tiny():
    rng = Random(311)
    seen = 0
    for j in range(4):
        for f in ("0101","1010"):
            short = f+'1'+'0'*j+'10'+'111'
            run = Run("",short,3,j,len(short)+1)
            assert run.simulate() == run.bit
            for _ in range(6):
                u = tuple(rng.randrange(256) for _ in range(run.width))
                z = tuple(rng.randrange(256) for _ in range(run.padded.bit_length()-1))
                assert evaluate(run,u,z) == brute(run,u,z)
                seen += 1
    print("unfolded code comparisons",seen)


def specimen(f,j,i,ell=3):
    # The early binary address i determines the U answer. The late unary
    # address j determines the ordinary prediction on exactly these bytes.
    e = program(ell,f)
    z = put(i,ell)+put(f,1<<ell)+'1'+'0'*j+'10'
    y = field(e)+field(z)+'1'*ell
    n = len(y)**8
    run = Run(HEAD,y,ell,j,n)
    return run, execute(parse(e),z,ell)


def physical():
    scores = [0,0]
    for f in range(256):
        for j in range(8):
            run, truth = specimen(f,j,j)
            assert run.simulate() == truth
            scores[truth] += 1
    print("physical matched",scores,"bits",len(HEAD),"in reader header")
    rng = Random(378)
    for f,j,i in [(1,7,0),(128,7,0)]:
        run, truth = specimen(f,j,i)
        answer = run.simulate()
        assert answer != truth
        print("m N T",len(run.payload),run.N,run.T,"U D",truth,int(answer))
        printed = []
        for _ in range(4):
            u = tuple(rng.randrange(256) for _ in range(run.width))
            z = tuple(rng.randrange(256) for _ in range(run.padded.bit_length()-1))
            printed.append(evaluate(run,u,z))
        for t, slot in [(0,0),(run.N,4),(run.c,2),(run.read,3),
                        (run.T,5),(run.read+1,0),(run.T+1,1)]:
            u = tuple((t>>i)&1 for i in range(run.width))
            bit = slot*run.span
            z = tuple((bit>>i)&1 for i in range(run.padded.bit_length()-1))
            value = (run.record(t)[slot] & 1) if t <= run.T else 0
            assert evaluate(run,u,z) == value
        print("extension probes",printed)


if __name__ == "__main__":
    tiny()
    physical()
