"""Put each old graph permission on a disjoint raw P4 using complementary square rings."""

from itertools import combinations, pairwise

from blind_hall_coverage_on_a_fixed_square_support import square_blocks
from blind_square_completions_on_components_of_four_vertices import edge_mask, equal_bit_pairing, missing_edges
from ordinary_clique_permissions_on_a_blind_square_host import CliqueCoverage


class SparseCliqueCoverage:
    def __init__(self, vertices, target=None):
        self.base = CliqueCoverage(vertices,target)
        self.w = vertices
        old_n = self.base.n
        old_tip = old_n-1
        self.target = self.base.target
        cursor = 0
        def fresh(count):
            nonlocal cursor
            result = tuple(range(cursor,cursor+count))
            cursor += count
            return result

        # Restrict an odd cyclic tournament, using a virtual vertex at even sizes.
        order = vertices if vertices%2 else vertices+1
        oriented = [(i,j) if j-i <= order//2 else (j,i) for i,j in combinations(range(vertices),2)]
        outgoing,incoming = [0]*vertices,[0]*vertices
        for i,j in oriented:
            outgoing[i] += 1
            incoming[j] += 1
        blocks = []
        self.rings = []
        for i in range(vertices):
            pairs = [fresh(2) for _ in range(max(outgoing[i],incoming[i])+2)]
            self.rings.append(pairs)
            for (z,b),(nxt,opp) in pairwise(pairs+pairs[:1]):
                blocks.append(((nxt,b),(z,opp)))
        out_idx,in_idx = [2]*vertices,[2]*vertices
        optional = []
        for i,j in oriented:
            optional.append((self.rings[i][out_idx[i]][0],self.rings[j][in_idx[j]][1]))
            out_idx[i] += 1
            in_idx[j] += 1

        # Symbols are either an ordinary old name or a physical ring name in a tuple.
        old_y = ((1 << old_n**2)-1)^self.base.fixed_missing
        wires = [(i,j) for i,j in missing_edges(old_n,old_y) if i != j]
        for i,pairs in enumerate(self.rings):
            (z0,b0),(z1,b1) = pairs[:2]
            a,b = 4*i,4*i+1
            wires.extend(((a,(z0,)),((b0,),b),(b,(b1,)),((z1,),a)))
        degrees = [0]*old_tip
        for pair in wires:
            for site in pair:
                if isinstance(site,int) and site != old_tip:
                    degrees[site] += 1
        self.chains = [fresh(max(d,1)) for d in degrees]
        old_blocks = square_blocks(old_tip//8)
        for rs,cs in old_blocks:
            blocks.append((tuple(self.chains[i][0] for i in rs),tuple(self.chains[j][-1] for j in cs)))
        self.true = fresh(sum(i == old_tip for i,j in wires))
        self.false = fresh(sum(j == old_tip for i,j in wires))
        if not self.true or not self.false:
            raise ValueError("the base counter requires both public constants")
        offsets = [0]*old_tip
        true_iter,false_iter = iter(self.true),iter(self.false)
        def port(site, control):
            if isinstance(site,tuple):
                return site[0]
            if site == old_tip:
                return next(control)
            label = self.chains[site][offsets[site]]
            offsets[site] += 1
            return label
        fixed = [(port(i,true_iter),port(j,false_iter)) for i,j in wires]
        self.links = []
        def equal(i,j):
            x,y,z = fresh(3)
            blocks.extend((((i,x),(y,z)),((y,z),(x,j))))
            self.links.append((i,j,x,y,z))
        for chain in self.chains:
            for old,new in pairwise(chain):
                equal(new,old)
        for row,col in pairwise((-1,*self.true)):
            equal(row,col)
        for row,col in pairwise((*self.false,-1)):
            equal(row,col)
        pad = (-len(blocks))%4
        if pad == 1:
            pad = 5
        spare = [fresh(2) for _ in range(pad)]
        blocks.extend(pairwise(spare+spare[:1]))
        self.n = cursor+1
        self.blocks = square_blocks(cursor//8)
        self.rows,self.cols = {},{}
        for (rs,cs),(real_r,real_c) in zip(blocks,self.blocks,strict=True):
            self.rows.update(zip(rs,real_r,strict=True))
            self.cols.update(zip(cs,real_c,strict=True))
        self.rows[self.true[-1]] = self.cols[self.false[0]] = cursor
        assert set(self.rows) == set(self.cols) == set(range(cursor))|{-1}
        assert len(set(self.rows.values())) == len(set(self.cols.values())) == self.n
        arcs = fixed+optional
        assert len({i for p in arcs for i in p}) == 2*len(arcs)
        self.diagonal = edge_mask(self.n, ((self.rows[i],self.cols[i]) for i in range(cursor)))
        self.fixed = self.diagonal | edge_mask(self.n, ((self.rows[i],self.cols[j]) for i,j in fixed))
        self.input_cells = [(self.rows[i],self.cols[j]) for i,j in optional]
        self.constant_ones = ((1 << self.n**2)-1) ^ (self.fixed | edge_mask(self.n,self.input_cells))
        self.read_cells = [(self.rows[self.chains[4*i][0]],self.cols[self.chains[4*i+2][-1]])
                           for i in range(vertices)]

    def permissions(self, graph):
        if graph < 0 or graph.bit_length() > len(self.input_cells):
            raise ValueError("expected the ordinary graph edge bits")
        present = (pair for bit,pair in enumerate(self.input_cells) if graph>>bit & 1)
        return self.constant_ones | edge_mask(self.n,present)

    def permission_projection(self):
        """Yield raw row-major constants as strings and source input labels as positive integers."""
        source = {self.n*i+j:e for e,(i,j) in enumerate(self.input_cells,1)}
        fixed = self.constant_ones.to_bytes((self.n**2+7)//8,"little")
        for k in range(self.n**2):
            yield source.get(k,"1" if fixed[k//8] >> (k%8) & 1 else "0")

    def read_guess(self, guess):
        return sum((guess >> (self.n*i+j) & 1) << e for e,(i,j) in enumerate(self.read_cells))

    def read_word(self, word):
        return sum((word >> i & 1) << e for e,(i,_) in enumerate(self.read_cells))

    def lift(self, selected):
        _,old = self.base.lift_subset(selected)
        values = [0]*(self.n-1)
        for i,chain in enumerate(self.chains):
            for name in chain:
                values[name] = old >> i & 1
        for i,ring in enumerate(self.rings):
            active = selected >> i & 1
            for z,b in ring:
                values[z],values[b] = active,1-active
        for p in self.true:
            values[p] = 1
        for i,j,_,y,_ in self.links:
            t = 1 if i == -1 else values[i]
            assert t == (0 if j == -1 else values[j])
            values[y] = t
        rows,cols = [0]*self.n,[0]*self.n
        rows[self.rows[-1]] = 1
        for i,val in enumerate(values):
            rows[self.rows[i]] = cols[self.cols[i]] = val
        return equal_bit_pairing(self.n,self.blocks,rows,cols)
