"""Late addresses inside the fixed universal payload.

The one-tape deterministic subset below has explicit fixed-width rows.
We really parse and run the rows, including the data-dependent targets.
The zero gap of the padded input is skipped only for a program whose
transition on every zero there is the identity on state and moves right.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def put(x, n):
    assert 0 <= x < 1 << n
    return f"{x:0{n}b}"


def field(x):
    return "1"*len(x)+"0"+x


def take(x):
    n = x.index("0")
    assert 2*n+1 <= len(x)
    return x[n+1:2*n+1], x[2*n+1:]


def explicit(w, rows):
    # Unary tape count 1, unary state-field width, then source, read,
    # destination, write, direction. 0 start, 1 accept, 2 reject.
    return "10" + "1"*w + "0" + "".join(
        put(s,w)+put(c,2)+put(t,w)+put(a,2)+put(d+1,2) for s,c,t,a,d in rows)


def parse(raw):
    assert raw.startswith("10")
    w = raw.index("0", 2)-2
    rows = {}
    raw = raw[3+w:]
    assert w > 0 and not len(raw) % (2*w+6)
    for i in range(0, len(raw), 2*w+6):
        r = raw[i:i+2*w+6]
        s, c, t, a, d = [int(r[i:j], 2) for i,j in ((0,w), (w,w+2),
                         (w+2,2*w+2),(2*w+2,2*w+4),(2*w+4,2*w+6))]
        assert (s,c) not in rows and 3 not in (c,a,d)
        rows[s,c] = (t, a, d-1)
    return rows


def execute(rows, z, t, state=0):
    tape = {i:int(c) for i,c in enumerate(z)}
    loc = 0
    for _ in range(t):
        state, tape[loc], step = rows.get((state,tape.get(loc,2)),(2,2,0))
        loc += step
        if state in (1,2):
            return int(state == 1)
    return 0


def program(ell, f, extra=0):
    """Share every bottom subfunction. f[j] is bit j, in address order."""
    d, b = 1 << ell, max(0, ell.bit_length()-2)
    assert 0 <= f < (1 << d)
    h = ell-b
    nxt = 3
    levels = [[0]]
    for j in range(1,h):
        levels.append(range(nxt,nxt+(1 << j)))
        nxt += 1 << j
    tails = [[2,1]]
    for j in range(1,b+1):
        tails.append(range(nxt,nxt+(1 << (1 << j))))
        nxt += 1 << (1 << j)
    rows = []
    for i, level in enumerate(levels):
        for j, name in enumerate(level):
            for c in (0,1):
                u = 2*j+c
                if i+1 == h:
                    key = (f >> (u << b)) & ((1 << (1 << b))-1)
                    t = tails[b][key]
                else:
                    t = levels[i+1][u]
                rows.append((name,c,t,c,1))
    for j in range(1,b+1):
        half = 1 << (j-1)
        for key, name in enumerate(tails[j]):
            for c in (0,1):
                t = tails[j-1][(key >> (c*half)) & ((1 << half)-1)]
                rows.append((name,c,t,c,1))
    rows.extend((nxt+i,0,2,0,1) for i in range(extra))
    return explicit(ell+4, rows)


def length(ell, f=0):
    return 2*len(program(ell, f))+2+3*ell


def fill(ell, f, m):
    a = m-length(ell)
    step = 2*(2*(ell+4)+6)
    extra, tail = divmod(a, step)
    assert extra >= 0
    w = program(ell, f, extra)
    t = ell + tail
    assert 2*len(w)+2+2*ell+t == m
    return w, t


def truth(y):
    raw, tail = take(y)
    z, ones = take(tail)
    assert set(ones) <= {"1"}
    return execute(parse(raw), z, len(ones))


def predictor():
    items = []
    for x, s in enumerate((0,3)):
        for c in (0,1):
            items.append((s,c,(0,3)[x^c],c,1))
        items.append((s,2,1 if x else 2,2,0))
    return explicit(2,items)


def branch(p, h, left, y, E):
    """left is the clock exponent, equal to one for this control."""
    rows = parse(p)
    assert left == 1 and h == field(p)+field(put(left,1))
    N = len(y)**E
    zeros = N-len(y)-len(h)
    assert zeros >= 0
    s = 0
    for c in h:
        s, a, step = rows[s,int(c)]
        assert (a,step) == (int(c),1)
    assert rows[s,0] == (s,0,1)
    when = len(h)+zeros
    return execute(rows, y, N+2-when, s)


def check_original_words():
    p = predictor()
    h = field(p)+field("1")
    seen, sample = set(), Counter()
    ell, E = 3, 8
    d = 1 << ell
    m = length(ell)
    for f in range(1 << d):
        raw = program(ell, f)
        answer, actual = 0, 0
        for j in range(d):
            z = put(j,ell)
            y = field(raw)+field(z)+"1"*ell
            assert len(y) == m
            bit = truth(y)
            pred = branch(p,h,1,y,E)
            actual |= bit << j
            answer |= pred << j
            assert bit == (f >> j)&1
            assert pred == (h+y).count("1") % 2
            sample[bit,pred] += 1
        assert actual == f
        seen.add(answer)
    # At this small width the two final targets 01 and 10 have equal parity.
    assert len(seen) == 1
    print("literal tables", 1 << d, "m", m, "N at E=8", m**E,
          "true,predicted", dict(sample), "response tables", sorted(seen))
    rng = Random(324685)
    larger = 0
    for ell in range(4,13):
        d = 1 << ell
        for m in (length(ell), length(ell)+1, length(ell+1)-1):
            f = rng.getrandbits(d)
            raw, t = fill(ell, f, m)
            table = parse(raw)
            for j in range(d):
                assert execute(table, put(j,ell), t) == (f >> j)&1
                larger += 1
    print("dense lookup memberships including filler", larger)


def forced_table(bank, d):
    """Choose a row far from every candidate. Work with integers only."""
    @lru_cache(None)
    def bad(r, distance, low):
        # Both tails, equality included
        return sum(comb(r,k) for k in range(r+1)
                   if min(k+distance, d-k-distance) <= low)
    low = max(j for j in range(-1,d//2) if len(bank)*bad(d,0,j) < 1 << d)
    mismatch = [0]*len(bank)
    row = 0
    for i in range(d):
        def option(bit):
            new = [old+(bit^((word >> i)&1)) for old,word in zip(mismatch,bank)]
            return sum(bad(d-i-1,k,low) for k in new), bit, new
        total, bit, mismatch = min(option(0),option(1))
        assert total < 1 << (d-i-1)
        row |= bit << i
    assert mismatch == [(word^row).bit_count() for word in bank]
    return row, min(mismatch), max(mismatch)


def check_constructive():
    # All affine response patterns here, not an assumption on a general p.
    ell = 8
    d = 1 << ell
    bank = [sum((((a & j).bit_count()+c)&1) << j for j in range(d))
            for a in range(d) for c in (0,1)]
    f, a, b = forced_table(bank,d)
    assert a == d-b
    # The actual predictor belongs to the list. Recover a concrete mistake.
    p = predictor()
    h = field(p)+field("1")
    pref = field(program(ell,f))
    errors = []
    vector = 0
    for j in range(d):
        y = pref+field(put(j,ell))+"1"*ell
        verdict = branch(p,h,1,y,8)
        vector |= verdict << j
        if verdict != truth(y):
            errors.append(j)
    assert vector in bank and a <= len(errors) <= b
    print("constructed control", len(bank), "responses,", a, b, "errors",
          len(errors), "first address", errors[0])


def partial():
    # Truncating the decoder can remove coordinates chosen by the data.
    d = 8
    trials = 0
    for q in range(d+1):
        for live in combinations(range(d),q):
            mask = sum(1 << i for i in live)
            for word in range(1 << q):
                value = sum(((word >> i)&1) << j for i,j in enumerate(live))
                assert sum(f & mask == value for f in range(1 << d)) == 1 << (d-q)
                trials += 1
    print("partial capacities", trials)


def sparse(f, d, r):
    """One old mark per r-bit chunk. Repetition of zero is a blank gap."""
    pos, marks = 0, []
    for start in range(0,d,r):
        gap = (f >> start) & ((1 << r)-1)
        pos += gap+1
        marks.append(pos)
    return marks


def read_sparse(marks, r, i):
    block, offset = divmod(i,r)
    visible = marks[:block+1]
    gap = visible[-1] - (visible[-2] if block else 0) - 1
    return (gap >> offset)&1


def read_spacings_or_stop(view, r, i):
    known, alarm, cap = view
    end = min(alarm, cap+1)
    # Recompute by scanning a window stopped just before the first omitted mark.
    q, bit = divmod(i, r)
    n, gap = 0, 0
    for cell in range(1, end):
        if cell in known:
            if n == q:
                return (gap >> bit)&1
            n += 1
            gap = 0
        else:
            gap += 1
    return None


def truncate():
    tables = Counter()
    d, r = 8, 2
    for R, w in product(range(1,17), range(5)):
        answers = {}
        for f in range(1 << d):
            marks = sparse(f, d, r)
            nearby = [j for j in marks if j <= R]
            key = tuple(nearby[:w]), nearby[w] if len(nearby) > w else R+1, R
            if key not in answers:
                answers[key] = tuple(read_spacings_or_stop(key,r,j) for j in range(d))
            for j,y in enumerate(answers[key]):
                seen = j//r+1
                assert (y is None) == (seen > w or marks[seen-1] > R)
                if y is None:
                    tables["cut"] += 1
                else:
                    assert y == (f >> j)&1
                    tables["preserved"] += 1
        for q in range(1, d+1):
            live = [v for v in answers.values() if sum(y is not None for y in v) >= q]
            # Every table with q early decisions belongs to this union.
            assert sum(min(w,sum(j <= R for j in sparse(f,d,r)))*r >= q
                       for f in range(1 << d)) <= len(live)*(1 << (d-q))
    print("truncated views", dict(tables))

def check_sparse():
    total = 0
    for ell in range(1,4):
        d = 1 << ell
        for f in range(1 << d):
            for r in range(1,ell+1):
                marks = sparse(f,d,r)
                assert len(marks) == (d+r-1)//r and marks[-1] <= len(marks)*(1 << r)
                for i in range(d):
                    assert read_sparse(marks,r,i) == (f >> i)&1
                    total += 1
    # Dropping offsets makes every table have exactly the same record.
    A, B = [sparse(f,8,2) for f in (0,1)]
    assert A != B and len(A) == len(B)
    assert read_sparse(A,2,0) != read_sparse(B,2,0)
    print("spaced recoveries", total, "same count, different offsets", A, B)


if __name__ == "__main__":
    check_original_words()
    check_constructive()
    partial()
    check_sparse()
    truncate()
