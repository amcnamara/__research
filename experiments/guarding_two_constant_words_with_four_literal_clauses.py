"""The input for the direct binary proposal and the multi-field negative test.

The verifier can check the original short contradictory core. The public
proposal sees only the shuffled proper clauses, with no gate chart.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from random import Random

from adding_binary_indicators_before_choosing_the_public_bit import propose, relabel, rename
from adding_a_local_correction_to_a_public_parity import read_cut
from forced_public_choices_in_two_activation_halves import ternary
from guarding_each_old_clause_against_a_certified_key import avoid
from recovering_a_witness_from_an_unsigned_public_duration import product_gate, ok


def partitions(n, seed):
    assert n % 4 == 0
    rng = Random(seed)
    out = []
    for _ in range(64):
        perm = list(range(1,n+1))
        rng.shuffle(perm)
        for i in range(0,n,4):
            out.append(tuple(x if rng.getrandbits(1) else -x for x in perm[i:i+4]))
    assert Counter(abs(x) for c in out for x in c) == dict.fromkeys(range(1,n+1),64)
    return out


@dataclass
class Arm:
    z: tuple
    t: int
    w: int
    address: tuple
    clause: tuple


class Two:
    def __init__(self, n, clauses):
        self.n = self.old = n
        self.rows = []
        self.ctrl = []

        def gate(x,y):
            t = self.site()
            self.rows.extend(product_gate(t,x,y,self.n))
            self.ctrl.append((t,x,y))
            return t

        def conjunction(s):
            q = s
            for v in range(2,n+1):
                q = gate(q, s*v)
            return q

        g = self.g = gate(-conjunction(1), -conjunction(-1))
        self.sel = [None]+[self.pin(0) for _ in range(n)]
        self.data = [None]+[(self.pin(0),self.pin(0)) for _ in range(n)]
        self.arms = []
        for c in clauses:
            assert len(c) == len(set(map(abs,c))) == 4
            for a in product((0,1),repeat=4):
                z = tuple(self.pin(1) for _ in range(4))
                for x,s,j in zip(c,a,z,strict=True):
                    i = abs(x)
                    self.rows.append((avoid(self.sel[i], s),
                                      avoid(self.data[i][s], int(x < 0)), j))
                t = self.site()
                self.rows.extend(product_gate(t, g, z[0], self.n))
                w = self.pin(0)
                self.rows.extend(((-t,-z[1],w), (-w,-z[2],-z[3])))
                self.arms.append(Arm(z,t,w,a,c))

    def site(self):
        self.n += 1
        return self.n

    def pin(self,target):
        x = self.site()
        self.rows.extend(ternary((self.g,x if target else -x), self.n))
        return x

    def controls(self, v):
        for t,a,b in self.ctrl:
            v[t] = (v[abs(a)] ^ (a < 0)) & (v[abs(b)] ^ (b < 0))

    def genuine(self,bit):
        v = bytearray(self.n+1)
        v[1:self.old+1] = [bit]*self.old
        self.controls(v)
        assert not v[self.g]
        for arm in self.arms:
            for j in arm.z:
                v[j] = 1
        return int.from_bytes(bytes(sum(b<<j for j,b in enumerate(v[i:i+8]))
                                    for i in range(1,self.n+1,8)), "little")

    def active(self,rng):
        """Affine description except w on exact matches. Use positive letter indices."""
        next_id = self.old

        def fresh():
            nonlocal next_id
            next_id += 1
            return next_id

        letter = [None]*(self.n+1)
        for i, v in enumerate(self.sel):
            if not i:
                continue
            b = rng.getrandbits(1)
            letter[v] = ("pin", b)
            letter[self.data[i][b]] = ("bit",i)
            letter[self.data[i][1-b]] = ("bit",fresh())
        for arm in self.arms:
            miss = tuple(j for j,x in enumerate(arm.clause)
                         if arm.address[j] != letter[self.sel[abs(x)]][1])
            if miss:
                for var,val in zip((*arm.z,arm.w), rng.choice(choices(miss)), strict=True):
                    letter[var] = ("bit",fresh()) if val is None else ("pin",val)
            else:
                for j,x in zip(arm.z,arm.clause,strict=True):
                    letter[j] = ("false",x)
                letter[arm.w] = ("both",*arm.clause[:2])
            letter[arm.t] = letter[arm.z[0]]
        return letter, next_id

    def substitute(self,v,letter,label):
        assert label not in (0, (1<<self.old)-1)
        a = bytearray(self.n+1)
        a[1:self.old+1] = [(label>>i) & 1 for i in range(self.old)]
        self.controls(a)
        assert a[self.g] == 1
        for j in range(self.g+1,self.n+1):
            op,*x = letter[j]
            if op == "pin":
                a[j] = x[0]
            elif op == "bit":
                a[j] = v[x[0]]
            else:
                assert op in ("false","both")
                a[j] = all(v[abs(t)] == int(t<0) for t in x)
        return a


def choices(miss):
    """A uniform draw gives half the weight to a double block when possible."""
    out = []
    left = [i for i in miss if i<2]
    right = [i for i in miss if i>=2]
    for i in miss:
        z = [1 if j not in miss else None for j in range(4)]
        z[i] = 0
        out.extend([(*z, int(i>=2))]*max(1, len(left)*len(right)))
    for i,j in product(left,right):
        z = [1 if k not in miss else None for k in range(4)]
        z[i] = z[j] = 0
        out.extend([(*z,None)]*len(miss))
    return out


def local_test():
    chances = [0]*5
    count = 0
    for s in range(16):
        d = tuple(j for j in range(4) if s>>j&1)
        modes = choices(d) if d else [()]
        for mode in modes:
            for i,x in enumerate(mode):
                if x is None:
                    chances[i] += Fraction(1,16*len(modes))
            for y in range(16):
                f = [(y>>i)&1 for i in range(4)]
                for v in product((0,1), repeat=mode.count(None)):
                    it = iter(v)
                    z = [next(it) if x is None else x for x in mode] if d else f+[f[0]*f[1]]
                    assert all(i in d or not f[i] or z[i] for i in range(4))
                    assert (not ((not z[0] or not z[1] or z[4])
                                 and (not z[4] or not z[2] or not z[3]))) == (s == 0 and y == 15)
                    count += 1
    assert min(chances) >= Fraction(1,8)
    print("substitution checks",count,"free",chances)


def violations(clauses,v):
    return sum(all(v[abs(x)] == int(x < 0) for x in c) for c in clauses)


def check(n, seed):
    rng = Random(seed+5)
    core = partitions(n,seed)
    counts = Counter(violations(core,v) for v in product((0,1),repeat=n+1) if not v[0])
    assert min(counts)>0
    p = Two(n,core)
    assert (p.n,len(p.rows)) == (1542*n-1,5392*n-5)
    for _ in range(2):
        letter, width = p.active(rng)
        for _ in range(3):
            v = bytearray(rng.getrandbits(1) for _ in range(width+1))
            label = rng.randrange(1, (1<<n)-1)
            assert violations(p.rows,p.substitute(v,letter,label)) == violations(core,v)
    cols, rows = rename(p.n, p.rows, rng)
    info = {}
    r = Random(123)
    cut = propose(p.n, rows, r, info)
    assert info["position"] is None
    assert cut.linear == Random(123).getrandbits(p.n)
    assert cut == read_cut(cut,p.n,0)
    words = [relabel(p.genuine(bit),cols) for bit in (0,1)]
    assert all(ok(rows,w) for w in words)
    a,b = words
    delta = a ^ b
    split = delta & -delta
    assert split and all(((t & delta).bit_count() ^ ((t ^ split) & delta).bit_count()) & 1
                         for t in [rng.getrandbits(p.n) for _ in range(64)])
    print("n,minimum,rows,sites,real distance", n,min(counts),len(rows),p.n,
          delta.bit_count(),info)


if __name__ == "__main__":
    local_test()
    for size,seed in ((8,81),(12,104),(16,91)):
        check(size,seed)
