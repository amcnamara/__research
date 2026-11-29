"""High-distance evidence on uniform signed matching words, with literal parity trees and pivot banks."""

from dataclasses import dataclass
from itertools import count

from physical_gibbs_comparisons_on_signed_matching_sources import exact_one_rows, read_source
from weak_numerical_lists_for_isolated_sat_measurements import isolated_formula


def pack(bits):
    """Pack a one-based array of named Boolean values."""
    result = bytearray((len(bits)+6)//8)
    for j,value in enumerate(bits[1:]):
        if value:
            result[j//8] |= 1 << (j%8)
    return int.from_bytes(result, 'little')


@dataclass(frozen=True)
class ParityCell:
    outside: tuple
    inside: tuple
    rhs: int

    def scopes(self):
        a,b,c = self.outside
        ab,bc,ca = self.inside
        return ((a if self.rhs else -a,ab,ca), (b,ab,bc), (c,bc,ca))

    def complete(self, bits):
        a,b,c = (bits[v] for v in self.outside)
        if a ^ b ^ c != self.rhs:
            raise ValueError("the external parity contradicts the triangle")
        first = a ^ (1-self.rhs)
        for site,left,right in zip(self.inside, (first,b,c), (b,c,first), strict=True):
            bits[site] = int(left == right == 0)


def parity_tree(leaves, rhs, fresh):
    if len(leaves) < 3 or rhs not in (0,1):
        raise ValueError("a parity tree requires at least three terminals")
    cells = []
    left = leaves[0]
    for bit in leaves[1:-2]:
        out = next(fresh)
        cells.append(ParityCell((left,bit,out),tuple(next(fresh) for _ in range(3)),0))
        left = out
    cells.append(ParityCell((left,leaves[-2],leaves[-1]),tuple(next(fresh) for _ in range(3)),rhs))
    return tuple(cells)


def complete_tree(cells, bits):
    for cell in cells[:-1]:
        left,bit,out = cell.outside
        bits[out] = bits[left] ^ bits[bit]
        cell.complete(bits)
    cells[-1].complete(bits)


class SharedMatchingSource:
    def __init__(self, clauses, variables, copies, *, disjoint_checks=False):
        self.old = read_source(clauses,variables)
        if type(copies) is not int or copies < 2 or not self.old.packets:
            raise ValueError("a nonempty signed source and at least two shares are required")
        self.copies = copies
        self.stages = 2 if disjoint_checks else 1
        self.groups = 3*len(self.old.packets)
        self.members = [[] for _ in range(variables)]
        self.flips = []
        self.split_scopes = []
        for packet_id,packet in enumerate(self.old.packets):
            self.split_scopes.append(tuple(3*packet_id+j for j in (1,2,3)))
            for port,(site,flip) in enumerate(packet):
                group = 3*packet_id+port
                self.members[site].append(group)
                self.flips.append(flip)
        if any(not group for group in self.members):
            raise ValueError("every old name must be used")
        self.pairs = tuple((group[0],copy) for group in self.members for copy in group[1:])
        self.target = sum((self.flips[a]^self.flips[b]) << i for i,(a,b) in enumerate(self.pairs))
        if disjoint_checks and any(len(group)>3 for group in self.members):
            raise ValueError("two stages cover old names with at most three contacts")
        used = [0]*self.groups
        self.check_blocks = []
        for a,b in self.pairs:
            self.check_blocks.append((self.stages*a + (used[a] if disjoint_checks else 0),
                                      self.stages*b + (used[b] if disjoint_checks else 0)))
            used[a] += 1
            used[b] += 1
        self.blocks = self.stages*self.groups
        shares = range(self.groups+1, self.groups+copies*self.blocks+1)
        fresh = count(shares.stop)
        local, outputs, terminals = [], [], []
        for group in range(self.groups):
            incoming = group+1
            for step in range(self.stages):
                block = self.stages*group+step
                data = self.share_names(block)
                local.append(parity_tree((incoming,*data),0,fresh))
                if disjoint_checks:
                    outgoing = next(fresh)
                    outputs.append((group+1,outgoing))
                    local.append(parity_tree((outgoing,*data),0,fresh))
                    incoming = outgoing
            terminals.append(incoming)
        self.local, self.outputs = tuple(local), tuple(outputs)
        self.terminals = tuple(terminals) if disjoint_checks else shares
        self.sink = parity_tree(self.terminals,len(self.split_scopes)%2,fresh)
        self.width = next(fresh)-1

    def share_names(self, group):
        first = self.groups+1 + group*self.copies
        return range(first, first+self.copies)

    def scopes(self):
        yield from self.split_scopes
        for tree in (*self.local,self.sink):
            for cell in tree:
                yield from cell.scopes()

    def clauses(self):
        for scope in self.scopes():
            yield from exact_one_rows(scope)

    def observation_rows(self):
        """Zero-based coordinates refer to the contiguous array of share bits."""
        block = (1 << self.copies)-1
        return tuple((block << (a*self.copies)) | (block << (b*self.copies)) for a,b in self.check_blocks)

    def basis_certificate(self):
        sides = (0,1) if self.stages == 2 else (1,)
        return tuple(sum(1 << (pair[k]*self.copies+j) for pair in self.check_blocks)
                     for k in sides for j in range(self.copies))

    def observed_formula(self):
        rows = tuple(mask << self.groups for mask in self.observation_rows())
        targets = tuple((self.target >> j) & 1 for j in range(len(rows)))
        return isolated_formula(self.clauses(), self.width, rows, targets)

    def evidence(self, word):
        """Evaluate every supplied equality from the actual individual share sites."""
        shares = word >> self.groups
        return sum(((shares & row).bit_count() % 2) << i for i,row in enumerate(self.observation_rows()))

    def decode(self, word):
        return sum((((word >> group[0]) & 1) ^ self.flips[group[0]]) << i for i,group in enumerate(self.members))

    def dense_queries(self, guarded):
        if guarded.width != self.old.variables:
            raise ValueError("the guarded original and the share source have different widths")
        block = (1 << self.copies)-1
        first = 1 << self.width
        for helper in guarded.helpers:
            group = self.members[helper-1][0]
            first |= block << (self.share_names(self.stages*group).start-1)
            first ^= self.flips[group] << self.width
        possible = self.members[guarded.guard_copy-1]
        guard = next((i for i in possible if not self.flips[i]), possible[0])
        return ((first,), (first ^ (1 << guard) ^ (self.flips[guard] << self.width),))

    def complete(self, choices, random_parts):
        """One chosen literal per original scope and D-1 independent bits per occurrence."""
        choices, random_parts = tuple(choices), tuple(random_parts)
        if len(choices) != len(self.split_scopes) or any(j not in (0,1,2) for j in choices):
            raise ValueError("one of the three literals is required at each split scope")
        if len(random_parts) != self.blocks:
            raise ValueError("one random part per share group is required")
        bits = bytearray(self.width+1)
        for scope,j in zip(self.split_scopes,choices,strict=True):
            for k,site in enumerate(scope):
                bits[site] = int(k == j)
        for old,out in self.outputs:
            bits[out] = bits[old]
        for block,part in enumerate(random_parts):
            if not 0 <= part < 1 << (self.copies-1):
                raise ValueError("share randomness outside the declared width")
            names = self.share_names(block)
            for j,site in enumerate(names[:-1]):
                bits[site] = (part >> j) & 1
            bits[names[-1]] = bits[block//self.stages+1] ^ (part.bit_count() % 2)
        for tree in self.local:
            complete_tree(tree,bits)
        complete_tree(self.sink,bits)
        return pack(bits)

    def draw_base(self, rng):
        return self.complete((rng.randrange(3) for _ in self.split_scopes),
                             (rng.getrandbits(self.copies-1) for _ in range(self.blocks)))

    def lift(self, old_word, random_parts):
        if not 0 <= old_word < 1 << self.old.variables:
            raise ValueError("invalid old word")
        choices = []
        for packet in self.old.packets:
            truth = [((old_word >> i) & 1) ^ neg for i,neg in packet]
            if sum(truth) != 1:
                raise ValueError("the old word fails an original scope")
            choices.append(truth.index(1))
        return self.complete(choices,random_parts)

    def path_bags(self):
        """A path decomposition of the actual Boolean primal before the additional observations."""
        length = self.blocks*self.copies
        life = {}

        def include(site, lo, hi):
            first,last = life.get(site,(lo,hi))
            life[site] = min(first,lo), max(last,hi)

        for j,scope in enumerate(self.split_scopes):
            for v in scope:
                include(abs(v),3*j*self.stages*self.copies,3*(j+1)*self.stages*self.copies-1)
        for j in range(length):
            include(self.groups+1+j,j,j)
        terminal_time = {v:(j+1)*self.stages*self.copies-1 for j,v in enumerate(self.terminals)} if self.outputs else {}
        for tree in (*self.local,self.sink):
            for cell in tree:
                if tree is self.sink and terminal_time:
                    t = max(terminal_time[v] for v in cell.outside if v in terminal_time)
                else:
                    t = max(v-self.groups-1 for v in cell.outside if self.groups < v <= self.groups+length)
                for v in (*cell.outside,*cell.inside):
                    include(v,t,t)
        start, finish = [[] for _ in range(length)], [[] for _ in range(length)]
        for v,(lo,hi) in life.items():
            start[lo].append(v)
            finish[hi].append(v)
        present = set()
        for births,deaths in zip(start,finish,strict=True):
            present.update(births)
            yield frozenset(present)
            present.difference_update(deaths)
