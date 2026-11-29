"""Compare two evaluations of a parity dependency using named binary XOR gates."""

from collections import Counter


def contradictory_dependency(rows):
    """Gaussian elimination with a row provenance bitset. Return an odd signed dependency."""
    basis = {}
    for index, row in enumerate(rows):
        if len(row) != 3 or 0 in row or len({abs(x) for x in row}) != 3:
            raise ValueError("expected three distinct signed sites in every row")
        support = sum(1 << (abs(x)-1) for x in row)
        rhs = (1 + sum(x < 0 for x in row)) % 2
        used = 1 << index
        while support:
            pivot = support.bit_length()-1
            if pivot not in basis:
                basis[pivot] = support, rhs, used
                break
            old_support, old_rhs, old_used = basis[pivot]
            support ^= old_support
            rhs ^= old_rhs
            used ^= old_used
        else:
            if rhs:
                return [i for i in range(index+1) if used >> i & 1]
    return None


def ancestors(index):
    while index:
        yield index
        index //= 2


class Rectangles:
    """Two products per occupied dyadic row/column rectangle; zero is the constant +1."""

    def __init__(self, scopes, source_count=None):
        if not scopes or any(len(row) != 3 or len(set(row)) != 3
                             or any(v <= 0 for v in row) for row in scopes):
            raise ValueError("expected a nonempty family of proper triples")
        self.columns = sorted({v for row in scopes for v in row})
        self.sites = max(self.columns) if source_count is None else source_count
        if self.sites < max(self.columns):
            raise ValueError("new gates must follow all original site names")
        self.row_base = 1 << (len(scopes)-1).bit_length()
        self.col_base = 1 << (len(self.columns)-1).bit_length()
        positions = {v: self.col_base+j for j, v in enumerate(self.columns)}
        occupied = {(i, j) for k, row in enumerate(scopes) for v in row
                    for i in ancestors(self.row_base+k) for j in ancestors(positions[v])}
        self.gates = []
        memo = {}

        def join(a, b):
            if not a or not b:
                return a or b
            key = tuple(sorted((a, b)))
            if key not in memo:
                self.gates.append(key)
                memo[key] = self.sites+len(self.gates)
            return memo[key]

        self.nodes = {}
        for i, j in sorted(occupied, reverse=True):
            if i >= self.row_base and j >= self.col_base:
                h = v = self.columns[j-self.col_base]
            else:
                row_halves, col_halves = self.halves(i, j)
                h_children = row_halves if i < self.row_base else col_halves
                v_children = col_halves if j < self.col_base else row_halves
                h = join(*(node[0] for node in h_children))
                v = join(*(node[1] for node in v_children))
            self.nodes[i, j] = h, v

    def read(self, i, j):
        return self.nodes.get((i, j), (0, 0))

    def halves(self, i, j):
        return ((self.read(2*i, j), self.read(2*i+1, j)),
                (self.read(i, 2*j), self.read(i, 2*j+1)))

    def supports_and_depths(self):
        supports = [0]+[1 << v for v in range(self.sites)]
        depths = [0]*len(supports)
        for a, b in self.gates:
            supports.append(supports[a] ^ supports[b])
            depths.append(1+max(depths[a], depths[b]))
        return supports, depths


def singleton(wire):
    return 1 << (wire-1) if wire else 0


class GramProof:
    """Equality of unit Gram vectors with square-free indices of size at most two."""

    def __init__(self, circuit):
        self.parent = {}
        self.counts = Counter()
        for z, (a, b) in enumerate(circuit.gates, start=circuit.sites+1):
            x, y, v = map(singleton, (a, b, z))
            # Each rotation has inner product E[XYZ]=1 by this actual gate equation.
            for left, right in ((v, x ^ y), (x, y ^ v), (y, x ^ v)):
                self.merge(left, right)
                self.counts["gate rotations"] += 1

    def root(self, mask):
        assert mask.bit_count() <= 2
        self.parent.setdefault(mask, mask)
        while self.parent[mask] != mask:
            self.parent[mask] = self.parent[self.parent[mask]]
            mask = self.parent[mask]
        return mask

    def merge(self, left, right):
        a, b = self.root(left), self.root(right)
        self.parent[max(a, b)] = min(a, b)

    def equal(self, left, right):
        return self.root(left) == self.root(right)

    def transfer(self, left, right, known_left, known_right):
        """Reassociate the same inner product, certified to equal one."""
        assert left ^ right == known_left ^ known_right
        assert self.equal(known_left, known_right)
        self.merge(left, right)
        self.counts["Gram transfers"] += 1
        self.counts["degree-four transfers"] += (left ^ right).bit_count() == 4

    def product_equal(self, a, b, c, d):
        """For singleton or identity indices, a=c and b=d imply ab=cd as Gram vectors."""
        self.transfer(a ^ b, c ^ b, a, c)
        self.transfer(c ^ b, c ^ d, b, d)

    def interchange(self, quad, row_products, col_products):
        """Given A=ab, B=cd, C=ac, D=bd, prove AB=CD at degree four."""
        a, b, c, d = quad
        A, B = row_products
        C, D = col_products
        self.transfer(A ^ b, a, A, a ^ b)
        self.transfer(C ^ c, a, C, a ^ c)
        self.transfer(A ^ C, b ^ c, A ^ b, C ^ c)
        self.transfer(B ^ c, d, B, c ^ d)
        self.transfer(D ^ b, d, D, b ^ d)
        self.transfer(B ^ D, b ^ c, B ^ c, D ^ b)
        self.transfer(A ^ B, C ^ D, A ^ C, B ^ D)
        self.counts["interchanges"] += 1


def verify_rectangle_proof(circuit):
    """Only use the declared gate equations, square cancellation, and degree-four PSD."""
    proof = GramProof(circuit)
    col_parities = {}
    for (i, j), (horizontal, vertical) in circuit.nodes.items():
        h, v = map(singleton, (horizontal, vertical))
        row_halves, col_halves = circuit.halves(i, j)
        row = tuple(tuple(map(singleton, node)) for node in row_halves)
        col = tuple(tuple(map(singleton, node)) for node in col_halves)
        if i < circuit.row_base and j < circuit.col_base:
            quad = [tuple(map(singleton, circuit.read(2*i+u, 2*j+t)))
                    for u in range(2) for t in range(2)]
            for left, right in (quad[:2], quad[2:]):
                proof.product_equal(left[0], right[0], left[1], right[1])
            proof.interchange([z[0] for z in quad], [z[0] for z in row], [z[1] for z in col])
        elif i < circuit.row_base or j < circuit.col_base:
            left, right = row if i < circuit.row_base else col
            proof.product_equal(left[0], right[0], left[1], right[1])
        assert proof.equal(h, v)

        if j >= circuit.col_base:
            if i >= circuit.row_base:
                col_parities[i, j] = v
            else:
                a, b = (col_parities.get((2*i+k, j), 0) for k in range(2))
                proof.product_equal(row[0][1], row[1][1], a, b)
                col_parities[i, j] = a ^ b
                assert proof.equal(v, a ^ b)
            if i == 1 and col_parities[i, j]:
                raise ValueError("the selected rows do not have even column multiplicities")
        elif i == 1:
            proof.product_equal(col[0][1], col[1][1], 0, 0)
            assert proof.equal(v, 0)
    assert proof.equal(singleton(circuit.read(1, 1)[0]), 0)
    return proof
