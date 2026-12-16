"""Select one signed exclusion by changing only uncited physical bits.

The large checks use literal binary masks and an explicit selector.
The tiny gate fixture and the short prefix scanner test their respective
rules. They do not implement a hypothetical universal solver.
"""

from itertools import product, combinations
from random import Random

from check_signed_answers_on_the_same_frozen_words import fits, complete


def dot(v, w, q):
    return sum(a*b for a,b in zip(v,w,strict=True)) % q


def inner(q):
    # Greedily bound the number of zero coordinates for every symbol.
    alphabet = list(product(range(q), repeat=2))
    b = 4*q*((q*q-1).bit_length())
    penalties = [1]*(len(alphabet)-1)
    zeros = [[j for j,x in enumerate(alphabet[1:]) if dot(x,v,q)==0] for v in alphabet]
    cells = []
    for _ in range(b):
        k = min(range(len(alphabet)), key=lambda i: sum(penalties[j] for j in zeros[i]))
        cells.append(alphabet[k])
        for j in zeros[k]:
            penalties[j] *= 2
    assert sum(penalties)*q**b <= (q*q-1)*(q+1)**b
    assert max(penalties) < 2**(2*b//q)
    return cells


def columns(q, width):
    # The exact degree-two extension case of the construction. Roots of
    # the first basis vector are the last q evaluation points.
    assert 3 <= width <= q
    nu = next(n for n in range(q) if all(x*x%q != n for x in range(q)))
    def mul(x,y):
        a,b=x
        c,d=y
        return ((a*c+nu*b*d)%q,(a*d+b*c)%q)

    points = [(a,b) for b in range(q) for a in range(q)]
    cells = inner(q)
    code = []
    for x in points:
        p = (1,0)
        for a,b in points[-q:]:
            p = mul(p, (x[0]-a,x[1]-b))
        basis = [p,(1,0)]
        for _ in range(width-2):
            basis.append(mul(basis[-1],x))
        for h in cells:
            code.append(tuple(dot(z,h,q) for z in basis))
    tail = code[-len(code)//q:]
    assert all(c[0]==0 and any(c[1:]) for c in tail)
    return code


def select(q, code, raw):
    step = q*q
    assert len(raw)==len(code)*step
    ans = [0]*len(code[0])
    for i,col in enumerate(code):
        x = sum(raw[step*i:step*(i+1)])
        for j,v in enumerate(col):
            ans[j] = (ans[j]+x*v)%q
    return tuple(int(x==1) for x in ans)


def coefficients(q, code, allowed, target):
    # Find independent columns as soon as enough whole residues are free.
    d = len(target)
    pivot = {}
    for j in allowed:
        vec = list(code[j])
        rep = {j:1}
        for i in sorted(pivot):
            a = vec[i]
            if not a:
                continue
            v,p = pivot[i]
            vec = [(x-a*y)%q for x,y in zip(vec,v)]
            for k,b in p.items():
                rep[k] = (rep.get(k,0)-a*b)%q
        if not any(vec):
            continue
        i = next(i for i,x in enumerate(vec) if x)
        f = pow(vec[i],-1,q)
        pivot[i] = ([x*f%q for x in vec],{k:b*f%q for k,b in rep.items()})
        if len(pivot)==d:
            break
    assert len(pivot) == d
    todo = list(target)
    result = {}
    for i in range(d):
        a = todo[i]
        v,p = pivot[i]
        todo = [(x-a*y)%q for x,y in zip(todo,v)]
        for k,b in p.items():
            result[k] = (result.get(k,0)+a*b)%q
    assert not any(todo)
    return result


def reach(q, code, initial, free, target):
    step = q*q
    residue = list(target)
    available = []
    raw = bytearray(initial)
    for i,v in enumerate(code):
        start = i*step
        positions = [k for k in range(start,start+step) if free[k]]
        for k in positions:
            raw[k] = 0
        if len(positions) >= q-1:
            available.append(i)
        count = sum(raw[start:start+step])
        residue = [(x-count*y)%q for x,y in zip(residue,v)]
    shifts = coefficients(q,code,available,residue)
    for i,b in shifts.items():
        start = i*step
        positions = [k for k in range(start,start+step) if free[k]]
        for k in positions[:b]:
            raw[k] = 1
    assert not any(x!=y and not v for x,y,v in zip(raw,initial,free,strict=True))
    assert select(q,code,raw) == target
    return raw


def faces(q, code, rng):
    width = len(code[0])
    size = len(code)*q*q
    k = 4*size//q
    # Puncture all but the worst-case number of whole blocks. Spend
    # q-2 free bits everywhere else, so those digits are not guaranteed.
    shortage = q*q-q+2
    whole, rem = divmod(k-len(code)*(q-2),shortage)
    order = list(range(len(code)))
    for style in range(4):
        if style==1:
            order.reverse()
        if style==2:
            order.sort(key=lambda i: code[i][0])
        if style==3:
            rng.shuffle(order)
        free = bytearray(size)
        for j,i in enumerate(order):
            start = i*q*q
            count = q*q if j<whole else q-2+(rem if j==whole else 0)
            free[start:start+count] = b"\1"*count
        assert sum(free)==k
        initial = bytearray(rng.randbytes(size)).translate(bytes(i%2 for i in range(256)))
        for target in product((0,1),repeat=width):
            yield initial,free,reach(q,code,initial,free,target),target


def distances(q, code):
    d = len(code[0])
    # Histogram reduction still checks every nonzero input to the code.
    from collections import Counter
    hist = Counter(code)
    z = max(sum(m for c,m in hist.items() if not dot(v,c,q))
            for v in product(range(q), repeat=d) if any(v))
    assert z*q < 3*len(code)
    return z


def tag(v):
    return b"\1"*len(v) + b"\0" + v


def untag(w):
    n = w.index(0)
    assert len(w) >= 2*n+1
    return w[n+1:2*n+1], w[2*n+1:]


def zero_path(z):
    i = 0
    while z[i] == z[i+1] == 0:
        i += 2
    return z[i:i+2]==b"\1\0", i+2


def pack(q, raw, j):
    n = len(raw)-len(raw)//q
    x = bytes(raw[:n])
    doubled = bytearray(2*n)
    doubled[::2] = doubled[1::2] = x
    z = bytes(doubled)+b"\1\0"+bytes(raw[n:])+bytes([0]*j+[1]+[0]*(2-j))
    return z


def literal_prefix(q,code,rng):
    # y = enc(tag) enc(z) 1^t with a fixed miniature program tag.
    n = len(code)*q*q
    t = 2*n+2
    prefix = n-n//q
    reads = 0
    assorted = set()
    for _ in range(6):
        raw = bytearray(n)
        raw[prefix:] = bytearray(rng.randbytes(n//q)).translate(bytes(i%2 for i in range(256)))
        actual = select(q,code,raw)
        assert actual[0]==0
        assorted.add(actual)
        for j in range(3):
            z = pack(q,raw,j)
            y = tag(b"\1\0") + tag(z) + b"\1"*t
            text,rest = untag(y)
            other,clock = untag(rest)
            assert text==b"\1\0" and clock==b"\1"*t and other==z
            reject,moves = zero_path(other)
            assert reject and moves==2*prefix+2 and moves<=t
            reads += 1
            for changed in (0,prefix//2,prefix-1):
                raw[changed] = 1
                assert zero_path(pack(q,raw,j))==(False,2*changed+2)
                raw[changed] = 0
    assert len(assorted)>1
    # The initial zero scanner can use all prefix bits. The remaining
    # symbols are physically present and affect other output coordinates.
    print("zero prefix",reads,"words",len(y),"raw bits",prefix,"cited",n//q,"free",
          len(assorted),"selected codes")


def signed_gate(q,code):
    # Three executions. An XOR relation is all the proof needs. It cites
    # bit 0 and neither of the two common but unknown inputs a and b.
    n = len(code)*q*q
    k = 4*n//q
    initial = bytearray(n)
    f = bytes(n-k)+b"\1"*k
    target = (1,0,0)
    raw = reach(q,code,initial,f,target)
    assert select(q,code,initial) != target and raw[0]==initial[0]==0
    def responses(a,b):
        return (a,b,a^b^raw[0])
    w = [responses(a,b) for a,b in product(range(2),repeat=2)]
    assert all(not fits(target,row) for row in w)
    assert all(set(tuple(v[i] for i in pair) for v in w)==set(product(range(2),repeat=2))
               for pair in combinations(range(3),2))
    for lower in (0,1):
        truth = (0,0,0) if lower else complete(target)
        for row in w:
            assert lower or row!=truth
        assert (truth in w) == bool(lower)
    print("signed gate",len(w),"legal rows",k,"free positions, each pair unrestricted")


def tiny():
    # All nonempty subcubes, including singletons. A deterministic choice
    # of pattern in each cube, with both honest and faulty lower answers.
    n=6
    masks = list(product((0,1),repeat=n))
    patterns = list(product((None,0,1),repeat=n))
    def pick(x):
        return (sum(x[:3])%2,sum(x[3:])%2)
    codes = set(map(pick,masks))
    face = {p:[x for x in masks if fits(p,x)] for p in patterns}
    threshold = 4
    for p in patterns:
        if p.count(None)>=threshold:
            assert set(map(pick,face[p]))==codes
    assert set(map(pick,face[(0,0,0,None,None,None)])) != codes
    big,uncovered,tight=0,0,0
    for p in patterns:
        for c in codes:
            charged = [x for x in face[p] if c==pick(x)]
            if p.count(None)>=threshold:
                assert len(face[p]) <= (1<<threshold)*len(charged)
                big += 1
            if not charged:
                assert len(face[p]) < 1<<threshold
                uncovered += 1
            if len(charged)*len(codes)==len(face[p]):
                tight += 1
    rng=Random(33)
    checks = 0
    for _ in range(1000):
        witness = {c:rng.choice(patterns) for c in codes}
        seen=set()
        errors = []
        for c,p in witness.items():
            seen.update(face[p])
            for x in face[p]:
                if pick(x)==c:
                    errors.append(x)
        assert len(set(errors))==len(errors)
        assert len(seen) <= (len(codes)+len(errors))*(1<<threshold)
        checks += 1
    print("tiny",big,"large cubes",uncovered,"misses",tight,"balanced",checks,"covers")


def counter():
    # Random access to the initial whole-input counter schedule.
    # Increment a at the next cell with a binary tape, cost 1+2*v2(a).
    for m in range(1,128):
        n = 2*m**5
        def ticks(a):
            return 3*a-2*a.bit_count()
        for a in {1,n,n//2,(1 << (n.bit_length()-1))}:
            cost=1+2*((a&-a).bit_length()-1)
            assert ticks(a)-ticks(a-1)==cost
            for t in {ticks(a-1)+1,ticks(a)}:
                lo,hi=1,n
                while lo<hi:
                    b=(lo+hi)//2
                    if ticks(b)<t:
                        lo=b+1
                    else:
                        hi=b
                assert lo==a
    print("127 counter lengths through",n)


if __name__ == "__main__":
    tiny()
    counter()
    rng=Random(261216)
    for q in (5,7):
        code = columns(q,3)
        print("q",q,"symbols",len(code),"maximum zeros",distances(q,code))
        trials = sum(1 for _ in faces(q,code,rng))
        print("all three-bit targets",trials,"tests")
        signed_gate(q,code)
        literal_prefix(q,code,rng)
