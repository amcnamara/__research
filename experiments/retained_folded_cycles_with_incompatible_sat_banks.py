"""Actual signed chart rows for two-bank conflicts and for an invisible three-bank cycle."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from random import Random

from connected_five_clause_folded_sat_fixture import encode_frames, numbered_rows, old_chain


@lru_cache(maxsize=None)
def points(missing):
    return tuple(8*x+y for x,y in product(range(8),repeat=2)
                 if x != missing[0] and y != missing[1])


@lru_cache(maxsize=None)
def support(missing):
    return sum(1 << z for z in points(missing))


def left_bit(z, positions, left):
    x, y = divmod(z, 8)
    index = ((x >> positions[0]) & 1) + 2*((y >> positions[1]) & 1)
    return (left >> index) & 1


def four_masks(bank=0):
    """Solve the four local XOR equations at each corner common to its incident charts."""
    first, left = (7,7) if bank == 0 else (0,4)
    domains = tuple(points((first, m)) for m in (7,0,3,0))
    demands = (1,1,1,0)
    masks = [0]*4
    for z in range(64):
        def allowed(values):
            for v in range(4):
                adjacent = domains[v-1], domains[v]
                if values[v] and any(z not in d or z == max(d) for d in adjacent):
                    return False
            for i, domain in enumerate(domains):
                if z in domain and left_bit(z, (0,i%2), left) == bank:
                    if values[i] ^ values[(i+1)%4] != demands[i]:
                        return False
            return True
        choices = [v for v in product((0,1), repeat=4) if allowed(v)]
        values = choices[(23*z+7) % len(choices)]
        for j, value in enumerate(values):
            masks[j] |= value << z
    assert len(set(masks)) == 4
    return tuple(masks)


@dataclass(frozen=True)
class Row:
    block: int
    missing: tuple
    masks: tuple
    indices: tuple
    signs: tuple


class RetainedCycles:
    def __init__(self, cells):
        base = old_chain(cells)
        self.old = tuple(tuple((-1 if corner >> j & 1 else 1)*abs(v)
                               for j,v in enumerate(scope))
                         for i,scope in enumerate(base) for corner in ((0,0,7,3,0)[i%5],))
        self.scopes = tuple(tuple(map(abs, self.old[5*i+slot]))
                            for i in range(cells) for slot in ((2,0) if i+1 < cells else (2,)))
        self.printable = {(tuple(map(abs,row)), sum((v<0)<<j for j,v in enumerate(row)))
                          for row in self.old}
        assert all(c == 5 for c in Counter(abs(v) for row in self.old for v in row).values())
        witness = {abs(v): int(abs(v)%3 == 1) for row in self.old for v in row}
        assert all(any(witness[abs(v)] != (v<0) for v in row) for row in self.old)
        self.frames = []
        self.gauges = {}
        self.used = set()
        self.truth_checks = 0
        self.rng = Random(74031)

    @staticmethod
    def key(block, missing, mask, index):
        top = points(missing)[-1]
        flip = (mask >> top) & 1
        return (block,mask ^ (support(missing) if flip else 0),index), flip

    def add(self, question, left, entries, anchors, mass, aligned_private=False):
        """Complete the remaining slots with fresh names and validate the proper 60-index injection."""
        used_indices = {i for row in entries.values() for i in row.indices}
        used_indices.update(48 + block%2 for block in anchors.values())
        free = iter(i for i in range(60) if i not in used_indices)
        frame = []
        for slot in range(30):
            bank = int(slot >= 15)
            proto, missing = question[bank]
            scope = self.scopes[proto]
            positions = tuple(scope.index(v) for v in left[0])
            row = entries.get(slot)
            if row is None:
                anchor = slot in anchors
                if anchor:
                    assert anchors[slot] == proto
                a = 48+proto%2 if anchor else next(free)
                b = next(free)
                options = [z for z in points(missing) if left_bit(z,positions,left[1]) != bank]
                for attempt in range(300):
                    first = 0 if anchor else self.rng.getrandbits(64) & support(missing)
                    second = first ^ support(missing) ^ (1 << self.rng.choice(options))
                    keys = [self.key(proto,missing,m,i)[0] for m,i in ((first,a),(second,b))]
                    if keys[1] not in self.used and (anchor or keys[0] not in self.used):
                        break
                else:
                    raise AssertionError("no fresh private completion at these indices")
                row = Row(proto,missing,(first,second),(a,b),(0,0))
            assert row.block == proto
            missing = row.missing
            assert all((scope,m) in self.printable for m in missing)
            first, second = row.masks
            domain = support(missing)
            assert not (first | second) & ~domain and first ^ second not in (0,domain)
            for z in points(missing):
                if left_bit(z, positions, left[1]) == bank:
                    assert (((first ^ second) >> z) & 1) ^ row.signs[0] ^ row.signs[1] == 1
                self.truth_checks += 1
            for mask,index,sign in zip(row.masks,row.indices,row.signs,strict=True):
                key, fold = self.key(proto,missing,mask,index)
                phase = sign ^ fold
                if aligned_private and slot not in entries and slot not in anchors and key not in self.used:
                    self.gauges[key] = phase ^ int(slot%15 >= 8)
                frame.append((key,phase))
                self.used.add(key)
        assert len({key[2] for key, _ in frame}) == len(frame) == 60
        assert left[1] < 8  # Canonical left table is zero at the all-one left label.
        self.frames.append((frame,mass))

    def emit(self, seed, copies):
        protocols = [([(key, -1 if bit ^ self.gauges.get(key,0) else 1) for key,bit in frame],mass)
                     for frame,mass in self.frames]
        return tuple(numbered_rows(encode_frames(protocols,seed),copies))

    def links(self):
        for i in range(len(self.scopes)-1):
            a,b = self.scopes[i:i+2]
            site = min(set(a)&set(b))
            first = (7,0) if i%2 == 0 else (0,0)
            second = (0,0) if i%2 == 0 else (7,0)
            self.add(((i,first),(i+1,second)),((site,site),7),{},
                     {0:i,15:i+1},1)


def disjoint_bank_cycles(cells, *, seed=6528, copies=2):
    packet = RetainedCycles(cells)
    masks = four_masks()
    for i in range(0,len(packet.scopes),2):
        scope = packet.scopes[i]
        normal = i,(7,0)
        for side in range(2):
            entries = {}
            for slot,e in enumerate(range(side,4,2)):
                missing = (7,(7,0,3,0)[e])
                entries[slot] = Row(i,missing,(masks[e],masks[(e+1)%4]),(e,(e+1)%4),
                                    (0,int(e==3)))
            packet.add((normal,normal),((scope[0],scope[side]),7),entries,{4:i},1)
        missing = (7,0)
        difference = sum(1 << z for z in points(missing) if left_bit(z,(0,0),1))
        for side,left in enumerate((1,4)):
            entries = {15:Row(i,missing,(0,difference),(4,5),(0,side))}
            packet.add((normal,normal),((scope[0],scope[0]),left),entries,{4:i},1)
    packet.links()
    return packet, packet.emit(seed,copies)


def three_bank_trap(cells, *, heavy=4, copies=2):
    """The first-zero chart is from the signed one-site repair control at 4cb7fdb6."""
    packet = RetainedCycles(cells)
    missing = (7,0)
    domain = support(missing)
    holes = [sum(1<<z for z in points(missing)
                 if next(j for j in range(3) if not (z//8 >> j)&1) == k) for k in range(3)]
    masks = (0,domain ^ holes[0],holes[0] ^ holes[1])
    for i in range(0,len(packet.scopes),2):
        scope = packet.scopes[i]
        normal = i,missing
        for side in range(3):
            entries = {}
            for j in range(15):
                p,q = side,(side+1)%3
                ix = 3*j+p,3*j+q
                sign = int(j>=7)
                entries[j] = Row(i,missing,(masks[p],masks[q]),ix,(sign,sign))
                for mask,index in zip((masks[p],masks[q]),ix):
                    key,fold = packet.key(i,missing,mask,index)
                    packet.gauges[key] = fold
            # A single old input site suffices to define this canonical left function.
            packet.add((normal,normal),((scope[side],scope[0]),5),entries,
                       {15:i} if side==0 else {}, heavy if side==1 else 1,aligned_private=True)
    packet.links()
    return packet,packet.emit(None,copies)


def guarded_triangle_banks(cells, *, heavy=32, copies=1):
    """A two-bank obstruction prevents every invisible triangle in the same cell."""
    if cells % 2 or heavy < 1:
        raise ValueError("expected an even number of old cells and positive heavy multiplicity")
    packet = RetainedCycles(cells)
    for i in range(0,len(packet.scopes),2):
        bank = (i//2)%2
        scope = packet.scopes[i]
        first, left = (7,7) if bank == 0 else (0,4)
        missing = first,7
        axes = (0,2,1)
        domain = support(missing)
        holes = [sum(1<<z for z in points(missing)
                     if next(j for j in axes if not (z%8 >> j)&1) == axis)
                 for axis in axes]
        triangles = (0,domain^holes[0],holes[0]^holes[1])
        square = four_masks(bank)
        for side, axis in enumerate(axes):
            entries = {}
            for j in range(13):
                a,b = side,(side+1)%3
                ix = 3*j+a,3*j+b
                sign = int(j>=6)
                entries[15*bank+j] = Row(i,missing,(triangles[a],triangles[b]),ix,(sign,sign))
                for mask,index in zip((triangles[a],triangles[b]),ix):
                    key,fold = packet.key(i,missing,mask,index)
                    packet.gauges[key] = fold
            if side != 1:
                for t,e in enumerate(range(axis,4,2)):
                    d = (first,(7,0,3,0)[e])
                    entries[15*bank+13+t] = Row(i,d,(square[e],square[(e+1)%4]),
                                                (40+e,40+(e+1)%4),(0,int(e==3)))
            normal = i,missing
            packet.add((normal,normal),((scope[0],scope[axis]),left),entries,
                       {15*(1-bank):i} if side==0 else {},
                       heavy if side==1 else 1,aligned_private=True)
    packet.links()
    return packet,packet.emit(None,copies)
