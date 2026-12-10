"""Choose an informative square matching by flow, or encode exact cover in disjoint P4s."""

from collections import defaultdict, deque
from itertools import pairwise

import networkx as nx

from blind_hall_coverage_on_a_fixed_square_support import square_blocks


def edge_mask(n, pairs):
    data = bytearray((n*n+7)//8)
    for row, col in pairs:
        pos = row*n+col
        data[pos//8] |= 1 << (pos%8)
    return int.from_bytes(data, "little")


def missing_edges(n, permissions):
    if permissions < 0 or permissions.bit_length() > n*n:
        raise ValueError("expected n² row-major positive permissions")
    mask = ((1 << (n*n))-1) ^ permissions
    while mask:
        bit = mask & -mask
        yield divmod(bit.bit_length()-1, n)
        mask -= bit


def equal_bit_pairing(n, blocks, rows, cols):
    """Columns carry 1 for unselected, rows carry 1 for selected."""
    selected = []
    for left, right in blocks:
        by_row = sorted(left, key=lambda i: (rows[i], i))
        by_col = sorted(right, key=lambda j: (cols[j], j))
        for i, j in zip(by_row, by_col, strict=True):
            if rows[i] != cols[j]:
                raise ValueError("square has unequal selected-port counts")
            selected.append((i, j))
    word = sum(bit << i for i, bit in enumerate(rows))
    word |= sum((1-bit) << (n+j) for j, bit in enumerate(cols))
    return edge_mask(n, selected), word


def bare_completion(n, blocks, pairs, row_block, exposed):
    """Route the old free row to the host-free row through complete balanced blocks."""
    rows, cols = [0]*n, [0]*n
    rows[exposed] = 1
    dummy = len(blocks)
    start = row_block[exposed]
    if start == dummy:
        return equal_bit_pairing(n, blocks, rows, cols)
    inverse = {j:i for i,j in pairs}
    via = {start: None}
    pending = deque([start])
    while pending and dummy not in via:
        block = pending.popleft()
        for j in blocks[block][1]:
            if j not in inverse:
                continue
            i = inverse[j]
            nxt = row_block[i]
            if nxt not in via:
                via[nxt] = (block,i,j)
                pending.append(nxt)
    if dummy not in via:
        return None
    block = dummy
    while block != start:
        block,i,j = via[block]
        rows[i] = cols[j] = 1
    return equal_bit_pairing(n, blocks, rows, cols)


def square_completion(n, permissions, *, blocks=None, use_bare_path=True):
    """Return (host matching, joint Hall word), or None, in 2^k poly(n) for k extra edges."""
    if blocks is None:
        if n <= 1 or n % 8 != 1:
            raise ValueError("the registered host has side 8m+1")
        blocks = square_blocks((n-1)//8)
    blocks = tuple(blocks)
    dummy = len(blocks)
    row_block, col_block = [dummy]*n, [dummy]*n
    for h, (left, right) in enumerate(blocks):
        if len(left) != len(right) or not left:
            raise ValueError("exposed-pair reader requires balanced complete blocks")
        for sites, names in ((left, row_block), (right, col_block)):
            for v in sites:
                if not 0 <= v < n or names[v] != dummy:
                    raise ValueError("overlap or out-of-range block endpoint")
                names[v] = h
    if row_block.count(dummy) != 1 or col_block.count(dummy) != 1:
        raise ValueError("expected one exposed host row and column")

    raw = tuple(missing_edges(n, permissions))
    graph = nx.Graph()
    graph.add_nodes_from(range(2*n))
    graph.add_edges_from((i, n+j) for i, j in raw)
    matching = nx.bipartite.maximum_matching(graph, top_nodes=range(n))
    pairs = [(i, matching[i]-n) for i in range(n) if i in matching]
    if len(pairs) != n-1:
        raise ValueError("the original missing graph must have matching rank n-1")
    row_id = {i: a for a, (i, j) in enumerate(pairs)}
    col_id = {j: a for a, (i, j) in enumerate(pairs)}
    exposed = next(i for i in range(n) if i not in row_id)
    installed = set(pairs)
    extra = [(row_id.get(i), col_id.get(j)) for i, j in raw if (i,j) not in installed]
    if use_bare_path and not extra:
        return bare_completion(n, blocks, pairs, row_block, exposed)

    def with_pin(pins, index, value, exposed_value):
        if index is None:
            return pins if value == exposed_value else None
        if index in pins:
            return pins if pins[index] == value else None
        return {**pins, index: value}

    def flow(pins):
        demand = [0]*(dummy+1)
        if row_block[exposed] != dummy:
            demand[row_block[exposed]] = 1
            demand[dummy] = -1
        network = nx.DiGraph()
        source, sink = -1, -2
        network.add_nodes_from((source, sink))
        choices = {}
        for a, (i,j) in enumerate(pairs):
            u, v = row_block[i], col_block[j]
            if a in pins:
                demand[u] += pins[a]
                demand[v] -= pins[a]
            elif u != v:
                mid = dummy+1+a
                network.add_edge(u, mid, capacity=1)
                network.add_edge(mid, v, capacity=1)
                choices[a] = (u, mid)
        for h, need in enumerate(demand):
            if need < 0:
                network.add_edge(source, h, capacity=-need)
            elif need > 0:
                network.add_edge(h, sink, capacity=need)
        volume, used = nx.maximum_flow(network, source, sink)
        if volume != sum(max(0,d) for d in demand):
            return None
        rows, cols = [1]*n, [0]*n
        for a, (i,j) in enumerate(pairs):
            bit = pins.get(a, 0)
            if a in choices:
                u, mid = choices[a]
                bit = used[u][mid]
            rows[i] = cols[j] = bit
        return equal_bit_pairing(n, blocks, rows, cols)

    pins = with_pin({}, row_id.get(row_block.index(dummy)), 1, 1)
    if pins is None:
        return None
    pins = with_pin(pins, col_id.get(col_block.index(dummy)), 0, 0)
    if pins is None:
        return None
    # Branch on the two literal reasons a missing cell is compatible. Use a stack
    # so the supported input length is independent of Python's recursion limit.
    choices = [(0, pins)]
    while choices:
        pos, fixed = choices.pop()
        while pos < len(extra):
            a, b = extra[pos]
            row_zero = with_pin(fixed, a, 0, 1)
            col_one = with_pin(fixed, b, 1, 0)
            pos += 1
            if row_zero is fixed or col_one is fixed:
                continue
            if row_zero is None and col_one is None:
                break
            if row_zero is not None and col_one is not None:
                choices.append((pos, col_one))
            fixed = col_one if row_zero is None else row_zero
        else:
            result = flow(fixed)
            if result is not None:
                return result
    return None


class ForestSquareCover:
    """Length-only host coordinates; raw clause dependence lies in isolated extra arcs."""

    def __init__(self, count):
        if count < 1:
            raise ValueError("expected at least one proper exact-one triple")
        self.count = count
        width = 8*count
        self.ones = tuple(range(2*width, 2*width+count))
        self.zeros = tuple(range(2*width+count, 2*width+3*count))
        cursor = 2*width+3*count
        blocks = [(rows, tuple(i+width for i in cols)) for rows,cols in square_blocks(count)]
        self.links = []

        def equal(row, col):
            nonlocal cursor
            x,y,z = range(cursor, cursor+3)
            cursor += 3
            blocks.extend((((row,x),(y,z)), ((y,z),(x,col))))
            self.links.append((row,col,x,y,z))

        for i in range(width):
            equal(i+width, i)
        # -1 denotes the unmatched raw row or column, before conversion to public labels.
        for row,col in pairwise((-1,*self.ones)):
            equal(row,col)
        for row,col in pairwise((*self.zeros,-1)):
            equal(row,col)
        if count % 2:
            a,b,c,d = range(cursor, cursor+4)
            cursor += 4
            blocks.extend((((a,b),(c,d)),((c,d),(a,b))))
        self.n = cursor+1
        self.terminal = cursor
        self.public_blocks = square_blocks((self.n-1)//8)
        self.row, self.col = {}, {}
        for (rows,cols),(canonical_rows,canonical_cols) in zip(blocks,self.public_blocks,strict=True):
            self.row.update(zip(rows,canonical_rows,strict=True))
            self.col.update(zip(cols,canonical_cols,strict=True))
        self.row[self.ones[-1]] = self.n-1
        self.col[self.zeros[0]] = self.n-1
        self.row[cursor] = self.row[-1]
        self.col[cursor] = self.col[-1]
        if len({self.row[i] for i in range(self.n)}) != self.n or len({self.col[i] for i in range(self.n)}) != self.n:
            raise ValueError("incomplete public host labelling")
        self.diagonal = edge_mask(self.n, ((self.row[i],self.col[i]) for i in range(cursor)))

    def permissions(self, clauses):
        if len(clauses) != self.count or any(len(c) != 3 or len(set(c)) != 3 for c in clauses):
            raise ValueError("expected the registered number of proper triples")
        occ = defaultdict(list)
        arrows = []
        width = 8*self.count
        for h, clause in enumerate(clauses):
            i = 8*h
            for name, pos in zip(clause, (i,i+1,i+5),strict=True):
                occ[name].append(pos)
            arrows.extend(((width+i+2,i+4), (width+i+4,i+2), (self.ones[h],i+6),
                           (width+i+3,self.zeros[2*h]), (width+i+7,self.zeros[2*h+1])))
        for indices in occ.values():
            arrows.extend((width+i,j) for i,j in pairwise(indices+indices[:1]))
        assert len(arrows) == width and len({i for pair in arrows for i in pair}) == 2*width
        extra = edge_mask(self.n, ((self.row[i],self.col[j]) for i,j in arrows))
        return ((1 << self.n**2)-1) ^ (self.diagonal | extra)

    def lift(self, clauses, assignment):
        width = 8*self.count
        if len(clauses) != self.count:
            raise ValueError("wrong number of clauses")
        values = [0]*self.n
        for h, clause in enumerate(clauses):
            x,y,z = (assignment[v] for v in clause)
            if any(b not in (0,1) for b in (x,y,z)) or x+y+z != 1:
                raise ValueError("old assignment violates an exact-one clause")
            values[8*h:8*h+8] = (x,y,x+y,0,x+y,z,1,0)
        values[width:2*width] = values[:width]
        for p in self.ones:
            values[p] = 1
        for row,col,x,y,z in self.links:
            t = 1 if row == -1 else values[row]
            assert t == (0 if col == -1 else values[col])
            values[y] = t
        rows, cols = [0]*self.n, [0]*self.n
        for i in range(self.n):
            rows[self.row[i]] = 1 if i == self.terminal else values[i]
            cols[self.col[i]] = 0 if i == self.terminal else values[i]
        return equal_bit_pairing(self.n, self.public_blocks, rows, cols)

    def recover(self, clauses, word):
        result = {}
        for h,clause in enumerate(clauses):
            for v, pos in zip(clause, (0,1,5),strict=True):
                value = word >> self.row[8*h+pos] & 1
                if result.setdefault(v,value) != value:
                    raise ValueError("saturated word disagrees on old occurrences")
            if sum(result[v] for v in clause) != 1:
                raise ValueError("saturated word violates an old exact-one clause")
        return result
