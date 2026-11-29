"""Compile literal signs to disjoint degree-preserving switches of a fixed graph."""

from collections import Counter
from itertools import combinations
from math import comb

from half_clique_on_an_almost_regular_degree_sequence import adjacency, cubic_bipartite
from pinned_gate_sign_cnf import zero_pad_rows
from signed_exact_cover_component_prints import packet


class SignedClauseSwitches:
    """The graph of missing permissions has fixed labelled degree two or three."""

    def __init__(self, clauses):
        rows = [tuple(row) for row in clauses]
        if any(len(row) != 3 or any(type(v) is not int or v == 0 for v in row) for row in rows):
            raise ValueError("three nonzero signed occurrences per clause required")
        self.original_rows = len(rows)
        while True:
            count = Counter(abs(v) for row in rows for v in row)
            half_cycles = sum(max(2,k) for k in count.values())
            q = half_cycles-len(rows)
            if q >= 3:
                break
            v = max(count,default=0)+1
            rows.append((v,-v,v))
        self.rows = tuple(rows)
        self.q = q
        self.outside_word = []
        self.fixed = []
        self.cycles = {}
        self.triangles = []
        self.switch = {}
        self.bounded_groups = []
        self.size = 0

        def new(length):
            start = self.size
            self.size += length
            return tuple(range(start,self.size))

        def repair():
            a,b,c,d,port = new(5)
            self.fixed.extend(((a,c),(a,d),(b,c),(b,d),(c,d),(a,port),(b,port)))
            self.outside_word.extend((a,b))
            self.bounded_groups.append(((a,b,c,d,port),2))
            return port

        for v,length in sorted(count.items()):
            ring = new(2*max(2,length))
            self.fixed.extend(zip(ring,ring[1:]+ring[:1]))
            self.cycles[v] = ring
            self.bounded_groups.append((ring,len(ring)//2))
        used = Counter()
        for g,row in enumerate(rows):
            tri = new(3)
            self.triangles.append(tri)
            self.bounded_groups.append((tri,1))
            self.fixed.extend(combinations(tri,2))
            for j,lit in enumerate(row):
                v = abs(lit)
                socket = 2*used[v]
                true,false = self.cycles[v][socket:socket+2]
                used[v] += 1
                self.switch[g,j] = (true,false,tri[j],repair())
        for v,ring in self.cycles.items():
            for endpoint in ring[2*used[v]:]:
                self.fixed.append((endpoint,repair()))
        assert self.size == 12*q
        self.cubic_size = self.size
        low = []
        for _ in range(2*q):
            a,b,*triple = new(5)
            self.fixed.extend((u,v) for u in (a,b) for v in triple)
            self.outside_word.extend(triple)
            low.extend(triple)
            self.bounded_groups.append(((a,b,*triple),3))
        pad = new(2*q)
        self.fixed.extend((pad[i],pad[j]) for i,j in cubic_bipartite(2*q))
        self.outside_word.extend(pad[:q])
        self.bounded_groups.append((pad,q))
        assert self.size == 24*q and len(low) == self.size//4
        low_set = set(low)
        order = [*low,*(i for i in range(self.size) if i not in low_set)]
        self.label = {v:i for i,v in enumerate(order)}

    def partition(self):
        """A half set must attain each of these independent-set upper bounds."""
        return [(tuple(self.label[v] for v in group),cap) for group,cap in self.bounded_groups]

    def graph(self, flips=()):
        flips = set(flips)
        if any(g < 0 or g >= self.original_rows or j not in (0,1,2) for g,j in flips):
            raise ValueError("invalid programmable occurrence")
        made = self.fixed[:]
        for (g,j),(true,false,clause,repair) in self.switch.items():
            positive = (self.rows[g][j] > 0) ^ ((g,j) in flips)
            bad,good = (false,true) if positive else (true,false)
            made.extend(((clause,bad),(repair,good)))
        return adjacency(self.size,((self.label[a],self.label[b]) for a,b in made))

    def witness(self,assignment,flips=()):
        flips = set(flips)
        word = self.outside_word[:]
        for v,ring in self.cycles.items():
            word.extend(ring[0 if assignment.get(v,False) else 1::2])
        for g,row in enumerate(self.rows):
            for j,lit in enumerate(row):
                true = bool(assignment.get(abs(lit),False)) ^ (lit < 0) ^ ((g,j) in flips)
                if true:
                    word.append(self.triangles[g][j])
                    break
            else:
                raise ValueError("assignment fails an original clause")
        assert len(word) == self.size//2
        return {self.label[v] for v in word}

    def decode(self,word,flips=()):
        word = set(word)
        flips = set(flips)
        graph = self.graph(flips)
        if (len(word) != self.size//2 or not word <= set(range(self.size))
                or any(word & graph[v] for v in word)):
            raise ValueError("expected an independent half set")
        answer = {v:self.label[ring[0]] in word for v,ring in self.cycles.items()}
        self.witness(answer,flips)
        return answer

    def positive_representatives(self,slot):
        """Two positive permission addresses reading respectively the flip bit and its complement."""
        true,false,clause,_ = self.switch[slot]
        g,j = slot
        bad,good = (false,true) if self.rows[g][j] > 0 else (true,false)
        positive = tuple(sorted((self.label[clause],self.label[bad])))
        negative = tuple(sorted((self.label[clause],self.label[good])))
        return positive,negative


class HalfCliqueClauses:
    """One variable sign per old permission, plus a fixed insertion-sort threshold."""

    def __init__(self,side):
        if side < 4 or side % 2:
            raise ValueError("even side at least four required")
        self.side = side
        self.reference = side+1
        self.edges = tuple(combinations(range(1,side+1),2))
        self.rows = [(self.reference,)*3]
        self.comparators = []
        self.slots = []
        count = self.reference
        stack = list(range(1,side+1))
        for end in range(1,side):
            for j in range(end,0,-1):
                a,b = stack[j-1:j+1]
                high,low = count+1,count+2
                count += 2
                self.rows.extend(((-a,high,high),(-b,high,high),(a,b,-high),
                                  (a,-low,-low),(b,-low,-low),(-a,-b,low)))
                self.comparators.append((a,b,high,low))
                stack[j-1:j+1] = [high,low]
        self.rows.append((stack[side//2-1],)*3)
        for a,b in self.edges:
            self.slots.append((len(self.rows),2))
            self.rows.append((-a,-b,-self.reference))

    def assignment(self,vertices):
        choice = set(vertices)
        data = {i:i in choice for i in range(1,self.side+1)}
        data[self.reference] = True
        for a,b,high,low in self.comparators:
            data[high],data[low] = data[a] or data[b],data[a] and data[b]
        return data

    def flips(self,word):
        if not 0 <= word < 1 << len(self.slots):
            raise ValueError("permission word out of range")
        return {slot for i,slot in enumerate(self.slots) if word >> i & 1}


def addressed_edge_panel(edge_index,left,right,gate_row,copy,window):
    """Five numbered clauses of a first-stage edge window and its three raw field bits."""
    z = left & right
    x,y = left & (1-right),(1-left) & right
    values, signs = (((left,z,x),(1,0,0)),((right,z,y),(1,0,0)),((x,y,int(left == right)),(0,0,0)))[gate_row]
    positive = [v ^ sign for v,sign in zip(values,signs)]
    inside = (positive[1],positive[2],positive[0])
    bits = [v for pair in zip(inside,values) for v in pair]
    polarities = [v for pair in zip((0,0,0),signs) for v in pair]
    native = 6*(6*(3*edge_index+gate_row)+copy)+window
    variables = tuple(range(3*native+1,3*native+4))
    flip = sum(polarities[(window+i)%6] << i for i in range(3))
    field = {v:bits[(window+i)%6] for i,v in enumerate(variables)}
    return 5*native,packet(variables,(1,),flip),field


def addressed_permission(n,index,enabled,both_chosen):
    """The actual eight final programming rows for an edge, at any even host side."""
    edges = comb(n,2)
    if not 0 <= index < edges:
        raise ValueError("edge address outside host")
    m = 24*(7*edges+1)
    site = 324*index+6
    a,b,c = range(60*m+1+3*index,60*m+4+3*index)
    rows = [*zero_pad_rows((a,b,c)),(-site,-a if enabled else a,b)]
    return 154*m+8*index,rows,{site:int(both_chosen),a:0,b:0,c:0}


def threshold_span(labels,threshold,multiply):
    """Use 0 as the target point and distinct nonzero field elements 1,...,m for the inputs."""
    if threshold <= 0:
        return [0],[]
    if threshold > len(labels):
        return [1],[]
    rows = []
    for point,label in enumerate(labels,1):
        vector = [1]
        for _ in range(1,threshold):
            vector.append(multiply(vector[-1],point))
        rows.append(((label,1),vector))
    return [1]+[0]*(threshold-1),rows


def substitute_span_predicates(program,predicates):
    """Each replaced row has its own block so that coefficients cannot mix between gates."""
    target,rows = program
    width = len(target)+sum(len(predicates[a][0]) for a,_ in rows if a in predicates)
    result = []
    start = len(target)
    for label,vector in rows:
        shared = list(vector)+[0]*(width-len(target))
        if label not in predicates:
            result.append((label,shared))
            continue
        goal,terms = predicates[label]
        stop = start+len(goal)
        shared[start:stop] = [-v for v in goal]
        result.append((None,shared))
        for name,data in terms:
            local = [0]*width
            local[start:stop] = data
            result.append((name,local))
        start = stop
    return list(target)+[0]*(width-len(target)),result
