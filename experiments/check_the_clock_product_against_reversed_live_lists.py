"""Splicing two clock segments in reversed lists of live bits.

Finite replay on one complete explicit two-tape transition table. The
generation is unrolled; its bits are easy. No circuit hardness is tested.
Every counterfactual run resumes actual transitions after one deliberate
array modification. Product changes use only cells in the chosen array.
"""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_frozen_column_after_last_address import field, program, put, truth

BL = 2
WIDTH = 5
RAW = b''.join(bytes(int(b) for b in put(x, WIDTH)) + bytes([x.bit_count() % 2])
               for x in range(1 << WIDTH))
ZONES = 16
BLOCK = WIDTH + 1
LEN = len(RAW)
STRIDE = LEN + 1
CELLS = ZONES * STRIDE


def code():
    """Signed alphabet and clocks as for the last-address control.

    Use a fixed count of forward steps per cell. A whole rewind uses
    a single control state for each zone and latch. Cell indices grow
    to the left of the input head's starting point.
    """
    order = [(stage, j, t) for j in range(ZONES) for stage in ("make",)
             for t in range(STRIDE)]
    for j in reversed(range(ZONES)):
        order.extend([("enter", j, 0), ("return", j, 0)])
        order.extend(("read", j, i) for i in range(LEN))
        if j:
            order.extend(("clear", j, i) for i in range(STRIDE))
    w = (6+2*len(order)).bit_length()
    rows = []
    def row(s, c, a, d, b, dx=0, dy=0):
        rows.append(put(s,w)+put(c,2)+put(a,2)+put(d,w)+put(c,2)+
                    put(b,2)+put(dx+1,2)+put(dy+1,2))

    for c in range(2):
        row(0,c,BL,0,BL,1)
    row(0,BL,BL,3,BL,-1)
    row(3,1,BL,3,BL,-1)
    row(3,0,BL,4,BL,-1)
    row(4,1,BL,5,BL,-1)
    row(5,1,BL,1,BL)
    row(5,0,BL,6,BL,0,-1)
    for i, (stage,j,t) in enumerate(order):
        for flag in (0,1):
            s = 6+2*i+flag
            next_state = s+2
            if stage == "make":
                new = RAW[t] if t < LEN else BL
                row(s,0,BL,next_state,new,0,0 if (t == LEN and j == ZONES-1) else -1)
            elif stage in ("clear", "enter"):
                row(s,0,BL,next_state,BL,0,1)
            elif stage == "return":
                for a in (0,1):
                    row(s,0,a,s,a,0,1)
                row(s,0,BL,next_state,BL,0,-1)
            else:
                assert stage == "read"
                for a in (0,1):
                    seen = int(flag or a != RAW[t])
                    d = (6+2*(i+1)+seen) if i+1 < len(order) else 2-seen
                    row(s,0,a,d,BL,0,-1)
    return "110"+"1"*w+"0"+"".join(rows), order


def decode(text):
    assert text[:3] == "110"
    w = text.index('0',3)-3
    data, n = text[4+w:], 2*w+12
    assert len(data) % n == 0
    table = {}
    for i in range(0,len(data),n):
        r = data[i:i+n]
        fields = [int(r[a:b],2) for a,b in [(0,w),(w,w+2),(w+2,w+4),
                  (w+4,2*w+4), *((z,z+2) for z in range(2*w+4,n,2))]]
        s,c,a,d,f,b,dx,dy = fields
        assert c == f and max(c,a,b,dx,dy) <= BL and (s,c,a) not in table
        table[s,c,a] = (d,b,dx-1,dy-1)
    return table


class Execution:
    def __init__(self, answer=0, trailer="010"):
        text, order = code()
        self.table = decode(text)
        self.header = field(text)+field("10")
        self.y = field(program(1, answer))+field("0"+trailer)+"1"*17
        assert truth(self.y) == answer
        self.n = len(self.y)**8
        assert self.n > len(self.y)+len(self.header)
        self.T = (self.n+2)**2
        # This skip includes the entire code, padding, and actual inner input.
        for c in (0,1):
            assert self.table[0,c,BL] == (0,BL,1,0)
        i, s = self.n, 0
        self.parser = {}
        for t in range(100):
            self.parser[self.n+t] = s
            c = BL if i == self.n else int(self.y[i-self.n])
            s, b, dx, dy = self.table[s,c,BL]
            i += dx
            if s in (1,2,6):
                break
            assert b == BL and dy == 0
        assert s in (1,6) and b == BL and dy == -(s == 6)
        self.entry = self.n+t+1
        self.exit = s
        if s == 1:
            return
        assert self.y[i-self.n] == "0" and self.entry > self.n+2
        self.make = [None]*ZONES
        self.read = [None]*ZONES
        self.deltas = []
        self.row = []
        a = 0
        work = bytearray([BL])*CELLS
        while s not in (1,2):
            phase, j, r = order[(s-6)//2]
            now = self.entry + len(self.row)
            if phase == "make" and r == 0:
                self.make[j] = (now, now+LEN)
            if phase == "enter":
                self.read[j] = (now, now+2*LEN+2)
            self.row.append((s,a))
            next_s, b, dx, dy = self.table[s,0,work[a] if a >= 0 else BL]
            assert dx == 0 and next_s != 1
            if a >= 0 and work[a] != b:
                work[a] = b
                self.deltas.append((now+1,a,b))
            a -= dy
            s = next_s
        self.end = self.entry+len(self.row)
        assert self.end < self.T and not any(x != BL for x in work)
        self.row.append((s,a))

    @lru_cache(maxsize=1024)
    def frame(self, t):
        """The omitted input tape is identical at a given time in every trace."""
        if t < self.entry:
            return (self.parser.get(t,0),-1,bytes([BL])*CELLS)
        s, i = self.row[min(t,self.end)-self.entry]
        work = bytearray([BL])*CELLS
        for changed,j,v in self.deltas:
            if changed > t:
                break
            work[j] = v
        return s,i,bytes(work)

    def changed(self, z, other, requested):
        """Check the literal transition table from the write through the latch."""
        start = self.make[z][1]
        s, i, w = self.frame(start)
        a = z*STRIDE
        assert w[a:a+LEN] == RAW and len(other) == LEN and RAW != other
        tape = bytearray(w)
        tape[a:a+LEN] = other
        recorded = {start:(s,i,bytes(tape))}
        for t in range(start,self.end):
            assert s not in (1,2)
            s,b,dx,dy = self.table[s,0,tape[i] if i >= 0 else BL]
            if i >= 0:
                tape[i] = b
            assert dx == 0
            i -= dy
            os,oi = self.row[t+1-self.entry]
            assert i == oi
            if t+1 in requested:
                recorded[t+1] = (s,i,bytes(tape))
            if t+1 <= self.read[z][0]:
                assert s == os
            if t+1 >= self.read[z][1]:
                assert s == (os+1 if os >= 6 else 1)
        assert s == 1 and all(v == BL for v in tape)
        recorded[self.end] = (s,i,bytes(tape))
        return {t: self.frame(t) if t < start else recorded[min(t,self.end)]
                for t in requested}


def windows(run, cuts, z):
    """Product offsets including both pre and post states."""
    (u,v),(r,s) = run.make[z],run.read[z]
    if any(u <= t <= v or r <= t <= s for t in cuts):
        return None
    left, right = (bisect_right(cuts,t)-1 for t in (u,r))
    a, b = cuts[left], cuts[right]
    return left,right,(u-a,v-a),(r-b,s-b)


def panel(run, cuts, z, tau, middle, latch):
    """All frozen starts, then the active component states.

    Start the slots strictly after consumption with the mismatch flag
    already set. No interior of either affected task is requested here.
    """
    live = [min(a+tau,b) for a,b in zip(cuts,cuts[1:])]
    starts = cuts[:-1]
    rows = []
    for t in starts + live:
        s, head, w = run.frame(t)
        if t >= run.read[z][1] and latch:
            s = 1 if s == 2 else s+1
        aligned = run.make[z][1] <= t <= run.read[z][0]
        pos = z*STRIDE
        if aligned:
            assert w[pos:pos+LEN] == RAW
            w = w[:pos]+middle+w[pos+LEN:]
        else:
            assert w[pos:pos+LEN] == bytes([BL])*LEN
        rows.append((t,s,head,w))
    return rows


def in_order(panel, z):
    """Read spatial cells from left to right. All lie at negative positions."""
    j = z*STRIDE
    return [tuple((w[i],head == i) for _,_,head,w in panel)
            for i in reversed(range(j,j+LEN))]


def try_swap(run, cuts, z, rng, size):
    _,_,(u,v),(r,s) = windows(run, cuts, z)
    assert v < r or s < u
    phases = [v] if v < r else [r,s]
    original = [panel(run,cuts,z,t,RAW,True) for t in phases]
    seq = [in_order(a,z) for a in original]
    # The arbitrary starting states account for all columns to the left.
    # At the restoration boundary the automaton must also give equal
    # answers on the hypothetical unmodified array and the mutated array.
    q = [rng.randrange(size) for _ in phases]
    moves = {(h,symbol):rng.randrange(size) for h in range(size)
             for stream in seq for symbol in set(stream)}

    def walk(streams):
        states = q[:]
        seen = defaultdict(list)
        for i in range(LEN):
            if i % BLOCK == 0 and 0 < i < LEN:
                seen[tuple(states)].append(i)
            for j,row in enumerate(streams):
                states[j] = moves[states[j],row[i]]
        return tuple(states),seen

    finish, seen = walk(seq)
    a,b,c = next(times[:3] for times in seen.values() if len(times) >= 3)
    old = RAW[::-1]
    other = (old[:a]+old[b:c]+old[a:b]+old[c:])[::-1]
    assert other != RAW
    replacement = [panel(run,cuts,z,t,other,True) for t in phases]
    for old,new in zip(original,replacement):
        for (t,state,h,w),(tt,ss,hh,ww) in zip(old,new):
            assert (t,state,h) == (tt,ss,hh)
            assert w[:z*STRIDE] == ww[:z*STRIDE] and w[(z+1)*STRIDE:] == ww[(z+1)*STRIDE:]
    assert walk([in_order(a,z) for a in replacement])[0] == finish
    # In particular, preserve the guessed starts *through* each period
    # of ordinary steps, even if a previous splice changed their contents.
    first = panel(run, cuts, z, 0, RAW, True)
    final = panel(run, cuts, z, run.T, other if v < r else RAW, True)
    k = len(cuts)-1
    assert first[:k] == first[k:] and first[0][1:] == run.frame(0)
    assert final[1:k] == final[k:-1] and final[-1][1] == 1
    legs = [(first,original[0]),(replacement[0],final)]
    if s < u:
        legs[1:] = [(replacement[0],replacement[1]), (original[1],final)]
    changed = run.changed(z, other,
        {row[0] for leg in legs for view in leg for row in view})
    for left,right in legs:
        assert left[:k] == right[:k]
        for (tl, *l), (tr, *a) in zip(left[k:], right[k:]):
            assert tl <= tr
            # Both endpoints lie on a single ordinary path. The path
            # containing a counterfactual change cannot use that step here.
            if tuple(l) == run.frame(tl) and tuple(a) == run.frame(tr):
                continue
            assert not (tl < run.make[z][1] <= tr)
            assert tuple(l) == changed[tl] and tuple(a) == changed[tr]
    # An early consumer never modifies a still frozen start. Restoring
    # its old contents is necessary for the producer to join that slot.
    if s < u:
        assert original[0] != replacement[0]
        assert original[1] != replacement[1]
    return len(phases)


def main():
    for answer in (0,1):
        for tag in ("0110","1110"):
            assert Execution(answer,tag).exit == 1
    run = Execution()
    assert run.row[-1][0] == 2
    print("header",len(run.header),"m",len(run.y),"N",run.n,"T",run.T,"stop",run.end)
    print("table",len(run.table),"lists",ZONES,"cells",LEN,"true moves after input",run.end-run.n)
    stats, rng = Counter(), Random(791)
    interesting = sorted({t+offset for pair in run.make+run.read for t in pair
                          for offset in (-1,0,1)} | {run.n//2,run.end+45})
    for k in range(1,4):
        for inner in combinations(interesting,k-1):
            cuts = [0,*inner,run.T]
            tasks = [windows(run,cuts,z) for z in range(ZONES)]
            clash = [(a,b) for a,b,(u,v),(r,s) in filter(None,tasks)
                     if not (v < r or s < u)]
            free = [z for z,w in enumerate(tasks) if w and
                    (w[2][1] < w[3][0] or w[3][1] < w[2][0])]
            assert len(clash) == len(set(clash)) and len(clash) <= k*k
            assert tasks.count(None) <= 2*k and free
            stats["cuts"] += 1
            for z in free:
                w = tasks[z]
                mode = 1 if w[2][1] < w[3][0] else 2
                stats["opportunities",mode] += 1
                if stats["spliced",mode] < 24 and rng.randrange(4) == 0:
                    assert try_swap(run,cuts,z,rng,3) == mode
                    stats["spliced",mode] += 1
    assert stats["spliced",2] == stats["spliced",1] == 24
    print(stats)


if __name__ == "__main__":
    main()
