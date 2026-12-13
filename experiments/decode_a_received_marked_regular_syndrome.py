"""Literal syndrome-only controls for the zero-diagonal regular prism decoder.

Small scalar codes here are the complete binary Hadamard sets at dimension
two or four. Enumerating all anchor subsets suffices at these sizes. The
growing proof replaces these lists and walks by polynomial procedures.
"""

from collections import Counter
from functools import lru_cache
from itertools import product

from check_inner_product_in_one_marked_regular_prism_coordinate import generator, xor
from tagged_rings_for_exact_affine_prism_switches import parity


def from_partial(basis, mask, value):
    """Lift specified cells in the span if the restriction is injective."""
    pivots = {}
    for v in basis:
        while x := v & mask:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
        else:
            return None
    v = 0
    while x := (value ^ v) & mask:
        p = x.bit_length()-1
        if p not in pivots:
            return None
        v ^= pivots[p]
    return v


def certify(lists, alpha, beta, cell, check, calls):
    """Two levels of the same transposed-row filter.

    Enumerate increasing indices, pruning erasures and wrong anchor pairs.
    At these fixed small widths one more than beta*n good anchors suffice.
    Check early whenever all remaining lists have size at most one.
    """
    n = len(lists)
    need = (alpha*n+999)//1000
    depth = beta*n//1000+1
    assert depth <= need

    def recur(first, chosen, rows):
        calls["nodes"] += 1
        if sum(bool(row) for row in rows) < need:
            return None
        if all(len(row) <= 1 for row in rows):
            solution = check({i: row[0] for i, row in enumerate(rows) if row})
            if solution is not None:
                return solution
            # Some singleton candidates may still be wrong. Keep trying.
        if chosen == depth:
            return None
        for i in range(first, n-depth+chosen+1):
            for candidate in rows[i]:
                wanted = [cell(candidate, j) for j in range(n)]
                new = [tuple(v for v in row if cell(v, i) == wanted[j])
                       for j, row in enumerate(rows)]
                new[i] = (candidate,)
                answer = recur(i+1, chosen+1, new)
                if answer is not None:
                    return answer
        return None

    return recur(0, 0, lists)


class MiniDecoder:
    def __init__(self, width):
        if width not in (2, 4):
            raise ValueError("complete small form sets only")
        self.n = n = 1 << width
        self.words = tuple(sum(parity(v & j) << j for j in range(n)) for v in range(n))
        self.sz = n*n
        self.calls = Counter()
        self.kernel_basis = [v for s, v in generator(width)[0].items() if s.bit_count() > 1]
        self.block = (1 << self.sz)-1
        # Basis of E A E^t, initially with A unrestricted.
        self.space = [sum(self.words[1 << j] << (n*k) for k in range(n) if k >> i & 1)
                      for i, j in product(range(width), repeat=2)]

    @lru_cache(None)
    def scalar(self, r):
        return tuple(v for v in self.words if 5*(v ^ r).bit_count() <= 2*self.n)

    def row(self, mat, j):
        return (mat >> (self.n*j)) & ((1 << self.n)-1)

    def slice(self, word, j):
        return (word >> (self.sz*j)) & self.block

    @lru_cache(None)
    def matrix(self, x, received):
        n = self.n
        lists = [self.scalar(self.row(received, j)) for j in range(n)]
        self.calls["ambiguous rows"] += sum(len(r) > 1 for r in lists)
        self.calls["scalar erasures"] += lists.count(())

        def check(rows):
            mask = sum(((1 << n)-1) << (n*i) for i in rows)
            obs = sum(r << (n*i) for i, r in rows.items())
            out = from_partial(self.space, mask, obs)
            if out is None or 200*(out ^ received).bit_count() > 37*n*n:
                return None
            if (out >> (x*n+x)) & 1:
                return None
            for i in range(n):
                if ((out >> (n*i+x)) ^ (out >> (n*i+i))) & 1:
                    return None
                for j in range(i):
                    if ((out >> (n*i+j)) ^ (out >> (n*j+i))) & 1:
                        return None
            return out

        ans = certify(lists, 530, 502, lambda w, i: (w >> i) & 1, check, self.calls)
        self.calls["slices"] += 1
        self.calls["matrix erasures"] += ans is None
        return ans

    @lru_cache(None)
    def tensor(self, received):
        lists = []
        for x in range(self.n):
            mat = self.matrix(x, self.slice(received, x))
            lists.append(() if mat is None else (mat,))

        def check(slices):
            mask = sum(self.block << (self.sz*j) for j in slices)
            obs = sum(s << (self.sz*j) for j, s in slices.items())
            out = from_partial(self.kernel_basis, mask, obs)
            if out is not None and 128*(out ^ received).bit_count() <= 17*self.n**3:
                return out
            return None

        ans = certify(lists, 280, 252, self.row, check, self.calls)
        self.calls["layers"] += 1
        self.calls["tensor erasures"] += ans is None
        return ans

def solve_affine(equations):
    """Eliminate affine expressions with the constant in bit zero."""
    pivots = {}
    for h in equations:
        while h > 1:
            i = h.bit_length()-1
            if i not in pivots:
                pivots[i] = h
                break
            h ^= pivots[i]
        else:
            if h:
                return None
    out = 1
    for i in sorted(pivots):
        out |= parity(pivots[i] & out) << i
    return out


def syndrome(layout, word):
    return bytearray(word[a] ^ word[b] ^ word[c] for a, b, c in layout.rows())


def circulation(rhs):
    best = None
    for a, b in product(range(2), repeat=2):
        w = bytearray((a, b))
        for r in rhs[:-2]:
            w.append(r ^ w[-2] ^ w[-1])
        if w[-2] ^ w[-1] ^ w[0] != rhs[-2] or w[-1] ^ w[0] ^ w[1] != rhs[-1]:
            continue
        if best is None or sum(w) < sum(best):
            best = w
    return best


def representative(layout, rhs):
    """Return a minimum-on-taps-and-padding solution. No short word supplied.

    Substitute from the printed checks. Leave two dense words as unknowns.
    In each chain the first two entries propagate by the XOR of neighboring
    check values, so only the two endpoints are needed in elimination.
    """
    if len(rhs) != layout.size or max(rhs) > 1:
        raise ValueError("one binary syndrome value per check")
    c = layout.c
    m, n, k = len(c.core), c.unpadded, layout.k
    b = c.size
    ties = 3*n-sum(layout.degree)+3*len(layout.triples)
    groups = 2*m+ties
    chains = groups+4*layout.groups
    assert chains+len(layout.triples)*(3*k-2) == layout.finish
    out = bytearray(layout.size)
    free = circulation(rhs[layout.finish:])
    if free is None:
        return None
    out[layout.finish:] = free
    taps = []
    for i in range(layout.groups):
        a, f, g, h = rhs[groups+4*i:groups+4*i+4]
        uv = a ^ f ^ g ^ h
        j = 2*n+5*i
        out[j:j+5] = bytes((a ^ uv, f ^ uv, g ^ uv, 0, uv))
        taps.extend(out[j:j+3])
    stream = iter(taps)
    expr = [0]*(2*n)
    constraints = []
    finals = len(c.core)-len(c.running)-c.base+b
    for copy in range(2):
        start = copy*n
        bits = [rhs[copy*m+i] ^ xor(next(stream) for _ in range(3-len(row)))
                for i, row in enumerate(c.core)]
        for j in range(b):
            expr[start+c.rep*j] = 1 << (1+copy*b+j)
        for i, (a, f) in enumerate(c.core[finals+len(c.running):]):
            expr[start+f] = expr[start+a] ^ bits[finals+len(c.running)+i]
        for i, (a, f, g) in enumerate(c.running):
            expr[start+g] = expr[start+a] ^ expr[start+f] ^ bits[finals+i]
        for i, row in enumerate(c.core[:finals]):
            res = xor(expr[start+j] for j in row) ^ bits[i]
            if c.base in row:
                expr[start+c.base] = res
            else:
                constraints.append(res)
    terminals = {}
    for i, triple in enumerate(layout.triples):
        for j, p in enumerate(triple):
            terminals[p*c.rep] = (i, j)
    ends = [[None]*6 for _ in layout.triples]
    head = 2*m
    for j, d in enumerate(layout.degree):
        for r in range(3-d):
            if r == 0 and j in terminals:
                idx, side = terminals[j]
                ends[idx][side] = expr[j] ^ rhs[head] ^ next(stream)
                ends[idx][side+3] = expr[j+n] ^ rhs[head+1] ^ next(stream)
                head += 2
            else:
                constraints.append(expr[j] ^ expr[n+j] ^ rhs[head] ^ next(stream))
                head += 1
    assert head == groups and next(stream, None) is None
    for i, end in enumerate(ends):
        # Both z ties are at the LAST layer.
        pos = chains+(3*k-2)*i
        a, f = end[:2]
        for _ in range(k-1):
            a ^= rhs[pos] ^ rhs[pos+1]
            f ^= rhs[pos] ^ rhs[pos+2]
            pos += 3
        constraints.extend((a ^ end[3], f ^ end[4], a ^ f ^ rhs[pos] ^ end[2],
                            end[2] ^ end[5]))
    x = solve_affine(constraints)
    if x is None:
        return None
    out[:2*n] = bytearray(parity(p & x) for p in expr)
    for i, end in enumerate(ends):
        a, f = (parity(x & p) for p in end[:2])
        for j in range(k):
            p = layout.fixed+3*k*i+3*j
            r = chains+(3*k-2)*i+3*j
            out[p] = a
            out[p+1] = f
            out[p+2] = a ^ f ^ rhs[r]
            if j+1 < k:
                a ^= rhs[r] ^ rhs[r+1]
                f ^= rhs[r] ^ rhs[r+2]
    assert syndrome(layout, out) == rhs
    return out


def read_bit(layout, rhs, decoder, log):
    """Public entry. The decoder takes no corruption, seed or anchor indices."""
    z = representative(layout, rhs)
    if z is None:
        log["inconsistent"] = True
        return None
    k = layout.k
    layers = [0]*k
    for i, triple in enumerate(layout.triples):
        start = layout.fixed+3*k*i
        for j, p in enumerate(triple):
            for level, bit in enumerate(z[start+j:start+3*k:3]):
                if bit:
                    layers[level] |= 1 << p
    decoded = Counter()
    for layer, multiplicity in Counter(layers).items():
        word = decoder.tensor(layer)
        decoded[word] += multiplicity
    attempts = []
    passed = set()
    for word, amount in decoded.items():
        if word is None:
            continue
        u = layout.lift(word)
        # The lift is zero on the remaining free coordinates. Each free
        # pair and the circulant were minimized already in representative.
        candidate = bytearray(a ^ f for a, f in zip(z, u))
        bit = candidate[layout.marker]
        weight = sum(candidate)
        assert syndrome(layout, candidate) == rhs
        attempts.append((amount, bit, weight))
        if weight <= layout.t:
            passed.add(bit)
    assert len(passed) <= 1
    log.update(distinct=len(set(layers)), attempts=attempts, erasures=decoded[None])
    return next(iter(passed), None)
