"""Three distinct occupied rows in a product encoding on the actual proper-clause permission cube."""

from itertools import combinations, product
from math import comb, isqrt

from pinned_gate_sign_cnf import zero_pad_rows


def named_cost(grid_rows, columns):
    return (grid_rows*columns+3+4*grid_rows+3*columns
            +3*max(0,grid_rows-3)+3*max(0,columns-3))


def dyadic_counts(j):
    """Report the largest square fitting every register in the declared n=2^j names."""
    n = 1 << j
    side = (isqrt(4*n+229)-13)//2
    if side < 3:
        raise ValueError("side too small for the square census")
    used = named_cost(side,side)
    assert used <= n < named_cost(side+1,side+1)
    menu = comb(side,3)*side**3
    dimension = (n**3+5*n+6)//6
    return side,used,menu,(menu-1).bit_length(),(dimension-1).bit_length()


def permission_index(n, row):
    """Zero-based index in the public lexicographic signed-clause catalogue."""
    ordered = sorted(row,key=abs)
    a,b,c = map(abs,ordered)
    if not 1 <= a < b < c <= n:
        raise ValueError("expected a proper signed triple")
    scopes = comb(n,3)-comb(n-a+1,3)+comb(n-a,2)-comb(n-b+1,2)+c-b-1
    signs = sum(int(lit > 0) << (2-j) for j,lit in enumerate(ordered))
    return 8*scopes+signs


class ThreeCellGrid:
    def __init__(self, grid_rows, columns, declared=None):
        if grid_rows < 3 or columns < 1:
            raise ValueError("the three occupied rows need three different row addresses")
        self.height,self.columns = grid_rows,columns
        self.cells = grid_rows*columns
        self.used = self.cells
        self.pads = self.allocate(3)
        self.rows = zero_pad_rows(self.pads)
        self.row_choices = [self.one_hot(grid_rows) for _ in range(3)]
        self.column_choices = [self.one_hot(columns) for _ in range(3)]
        self.first_two = self.allocate(grid_rows)
        for i,t in enumerate(self.first_two):
            row_flags = [group[0][i] for group in self.row_choices]
            for a,b in combinations(row_flags,2):
                self.binary(-a,-b)
            self.rows.append((-t,row_flags[0],row_flags[1]))
            for j in range(columns):
                x = self.cell(i,j)
                self.rows.append((-x,t,row_flags[2]))
                for r,group in zip(row_flags,self.column_choices):
                    c = group[0][j]
                    self.rows.extend(((-r,-c,x),(-r,-x,c)))
        assert self.used == named_cost(grid_rows,columns)
        self.n = self.used if declared is None else declared
        if self.n < self.used:
            raise ValueError("the declared variable count omits an auxiliary name")
        self.rows.extend((-v,self.pads[0],self.pads[1]) for v in range(self.used+1,self.n+1))

    def allocate(self, count):
        first = self.used+1
        self.used += count
        return tuple(range(first,self.used+1))

    def binary(self, x, y):
        self.rows.append((x,y,self.pads[0]))

    def one_hot(self, count):
        names = self.allocate(count)
        for a,b in combinations(names,2):
            self.binary(-a,-b)
        splits = self.allocate(max(0,count-3))
        if count <= 3:
            self.rows.append((*names,*self.pads[:3-count]))
        else:
            self.rows.append((names[0],names[1],splits[0]))
            self.rows.extend((-a,x,b) for a,x,b in zip(splits,names[2:-2],splits[1:]))
            self.rows.append((-splits[-1],names[-2],names[-1]))
        return names,splits

    def cell(self, i, j):
        return 1+i*self.columns+j

    def triples(self):
        for indices in combinations(range(self.height),3):
            for cols in product(range(self.columns), repeat=3):
                yield tuple(self.cell(i,j) for i,j in zip(indices,cols))

    def extend(self, selected):
        """The order of the three named cells is the role assignment, with a complete auxiliary fill."""
        if len(selected) != 3 or any(not 1 <= x <= self.cells for x in selected):
            raise ValueError("expected three genuine cell names")
        positions = [divmod(x-1,self.columns) for x in selected]
        if len({i for i,j in positions}) != 3:
            raise ValueError("two selected names share a row")
        values = bytearray(self.n+1)
        for role,(i,j) in enumerate(positions):
            values[self.cell(i,j)] = 1
            if role < 2:
                values[self.first_two[i]] = 1
            for (names,splits),index in ((self.row_choices[role],i),(self.column_choices[role],j)):
                values[names[index]] = 1
                for t,split in enumerate(splits):
                    values[split] = index >= 2+t
        return values

    @staticmethod
    def satisfies(rows, word):
        return all(any(bool(word[abs(v)]) == (v > 0) for v in r) for r in rows)
