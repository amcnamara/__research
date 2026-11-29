"""Refine a folded ternary row into an ordinary signed row carrying a prescribed Pauli product."""

from itertools import product

from rounding_named_pauli_clause_measurements import multiply, symplectic


def pauli_row_labels(width, direction, pivot_sign, target, axis, left_sign):
    """Return the two Hermitian labels. Their product is the signed pivot times the target sign."""
    if not 0 <= axis < 4**width or not 0 <= direction < 4**width:
        raise ValueError("Pauli direction outside the given register")
    if symplectic(axis,direction,width):
        raise ValueError("the requested axis does not commute with the pivot")
    if any(v not in (0,1) for v in (pivot_sign,target,left_sign)):
        raise ValueError("expected binary signs")
    second = axis^direction
    phase = multiply(axis,second,width)
    return (axis,left_sign),(second,left_sign^pivot_sign^target^(phase//2))


def row_choices(width,direction,pivot_sign,target):
    return (pauli_row_labels(width,direction,pivot_sign,target,a,s)
            for a,s in product(range(4**width),range(2)) if not symplectic(a,direction,width))


class IndexedPauliLift:
    """Address every refined old star and named Pauli without materializing the full enumeration.

    Each input row is ordered pivot first. Its old exterior names already include the original
    injection. Every star has the same size and distinct exterior names.
    """

    def __init__(self,clauses,width):
        self.width = width
        self.n = 4**width
        self.radix = 2*self.n
        self.groups = {}
        exterior = set()
        for p,a,b in clauses:
            self.groups.setdefault(abs(p),[]).append((p,a,b))
            exterior.update((abs(a),abs(b)))
        sizes = {len(rows) for rows in self.groups.values()}
        if len(sizes)!=1 or set(self.groups)&exterior:
            raise ValueError("need fixed-size stars and a disjoint pivot shore")
        r = sizes.pop()
        if any(len({abs(v) for row in rows for v in row[1:]})!=2*r for rows in self.groups.values()):
            raise ValueError("each input star needs distinct old exterior names")
        self.repeats = self.radix**(r+1)
        self.exteriors = sorted(exterior)
        self.ext_index = {v:i for i,v in enumerate(self.exteriors)}
        self.pivots = sorted(self.groups)
        self.offset = len(exterior)*self.radix

    def named_site(self,site):
        """Return the old name and the signed Pauli for this refined site."""
        if site<1:
            raise ValueError("site numbers start at one")
        if site<=self.offset:
            block,digit = divmod(site-1,self.radix)
            return self.exteriors[block],divmod(digit,2)
        block,address = divmod(site-1-self.offset,self.repeats)
        return self.pivots[block],divmod(address%self.radix,2)

    def star(self,block,address):
        if not (0<=block<len(self.pivots) and 0<=address<self.repeats):
            raise ValueError("star address outside its block")
        pivot = 1+self.offset+block*self.repeats+address
        remaining,pivot_digit = divmod(address,self.radix)
        direction,sign = divmod(pivot_digit,2)
        d = 1<<self.width
        dual = ((direction&(d-1))<<self.width)|(direction>>self.width)
        result = []
        for p,a,b in self.groups[self.pivots[block]]:
            remaining,digit = divmod(remaining,self.radix)
            axis,left_sign = divmod(digit,2)
            if symplectic(axis,direction,self.width):
                axis ^= dual&-dual
            target = 1^(p<0)^(a<0)^(b<0)
            left,right = pauli_row_labels(self.width,direction,sign,target,axis,left_sign)
            pair = []
            for literal,(label,phase) in zip((a,b),(left,right)):
                name = 1+self.ext_index[abs(literal)]*self.radix+2*label+phase
                pair.append(-name if literal<0 else name)
            result.append((-pivot if p<0 else pivot,*pair))
        return result


class FoldedStarPrint:
    """Keep the actual old right name in each refined address and reuse it across pivot contexts."""

    def __init__(self,width):
        self.width = width
        self.operators = {}
        self.exteriors = {}
        self.projected = {}
        self.clauses = []
        self.parents = []

    def exterior(self,name,index,label):
        key = (name,index,*label)
        if key not in self.exteriors:
            site = len(self.operators)+1
            self.exteriors[key] = site
            self.operators[site] = label
            self.projected[site] = name
        return self.exteriors[key]

    def star(self,old_pivot,direction,pivot_sign,rows):
        """Rows give the old signed pair, the two copy indices and the first signed axis."""
        indices = [i for _,_,_,ij,_,_ in rows for i in ij]
        if len(set(indices))!=len(indices):
            raise ValueError("a complete tuple uses distinct copy indices")
        pivot = len(self.operators)+1
        self.operators[pivot] = (direction,pivot_sign)
        self.projected[pivot] = old_pivot
        for sigma,a,b,(i,j),axis,sign in rows:
            target = 1^sigma^(a<0)^(b<0)
            left,right = pauli_row_labels(self.width,direction,pivot_sign,target,axis,sign)
            u = self.exterior(abs(a),i,left)
            v = self.exterior(abs(b),j,right)
            self.clauses.append(((-1)**sigma*pivot,(-1)**(a<0)*u,(-1)**(b<0)*v))
            self.parents.append(((-1)**sigma*old_pivot,a,b))

    def lift_word(self,old_word):
        return {site:old_word[parent] for site,parent in self.projected.items()}


def native_pauli_extension(clauses,operators,width,decorated):
    """Give every numbered microscopic site a Pauli and every native OR a protective subparity."""
    from check_sat_loss_at_five_row_junctions import print_native
    from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities,verify
    if not verify(clauses,full_literal_parities(clauses),width,operators):
        raise ValueError("need a signed full-parity table on the source")
    anchor,end,blocks = print_native(clauses,decorated)
    table = dict(operators)
    table[anchor] = (0,0)
    cursor = anchor
    masks = []
    for clause in clauses:
        prefix = (0,0)
        for lit in clause:
            axis,sign = operators[abs(lit)]
            sign ^= lit<0
            phase = multiply(prefix[0],axis,width)
            assert phase%2==0
            updated = (prefix[0]^axis,prefix[1]^sign^(phase//2))
            table[cursor+1] = updated
            table[cursor+2] = (axis,sign)
            table[cursor+3] = (0,1)
            masks.extend((7,7,7,7,4))
            cursor += 3
            if decorated:
                cursor += 1
                table[cursor] = (prefix[0],prefix[1]^1)
                masks.extend((5,5))
            prefix = updated
        assert prefix==(0,1)
        cursor += 1
        table[cursor] = (0,0)
        masks.extend((3,3,3,3))
    assert cursor==end
    return [row for block in blocks for row in block],table,masks
