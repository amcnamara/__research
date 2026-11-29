"""Infer a switched matching-error syndrome by agreement on small connected row sets."""

from collections import defaultdict
from dataclasses import dataclass

from affine_product_side_search import solve_rows


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def dependencies(rows):
    pivots = {}
    checks = []
    for i, a in enumerate(rows):
        combination = 1 << i
        while a and a.bit_length() in pivots:
            other, tag = pivots[a.bit_length()]
            a ^= other
            combination ^= tag
        if a:
            pivots[a.bit_length()] = (a,combination)
        else:
            checks.append(combination)
    return tuple(checks)


class PatchParity:
    def __init__(self, scopes, right_sides):
        if not scopes or len(scopes) != len(right_sides) or any(b not in (0,1) for b in right_sides):
            raise ValueError("one binary right side per nonempty set of scopes is required")
        self.scopes = tuple(tuple(map(abs,row)) for row in scopes)
        if any(len(row)!=3 or len(set(row))!=3 or min(row)<1 for row in self.scopes):
            raise ValueError("expected proper ternary rows")
        self.names = sorted({v for row in self.scopes for v in row})
        position = {v:j for j,v in enumerate(self.names)}
        self.rows = [sum(1<<position[v] for v in row) for row in self.scopes]
        self.rhs = tuple(right_sides)
        self.stars = defaultdict(int)
        for i, row in enumerate(self.scopes):
            for v in row:
                self.stars[v] |= 1 << i
        self.near = [self.neighbors(i) for i in range(len(self.rows))]
        self.rank = len(self.rows)-len(dependencies(self.rows))

    def neighbors(self, i, max_degree=None):
        result = 0
        for v in self.scopes[i]:
            star = self.stars[v]
            if max_degree is None or star.bit_count() <= max_degree:
                result |= star
        return result & ~(1 << i)

    def consensus(self, patch):
        """Return (globally indexed known mask, forced-one mask), or None if infeasible."""
        take = list(indices(patch))
        if not take or take[-1] >= len(self.rows):
            raise ValueError("expected a nonempty subset of input rows")
        tests = dependencies([self.rows[j] for j in take])
        if not tests:
            return 0, 0
        b = sum(self.rhs[j] << i for i,j in enumerate(take))
        wanted = sum(((test&b).bit_count()%2) << i for i,test in enumerate(tests))
        # A proposed error mask is attainable iff its dual checks equal wanted.
        signatures = [sum(((test>>i)&1)<<k for k,test in enumerate(tests)) for i in range(len(take))]
        near = [sum(((self.near[j]>>l)&1)<<k for k,l in enumerate(take)) for j in take]
        all_rows = (1 << len(take))-1
        union, intersection = 0, all_rows
        feasible = False

        def visit(remaining, matched, syndrome):
            nonlocal feasible, union, intersection
            if feasible and union == all_rows and not intersection:
                return
            if not remaining:
                if syndrome == wanted:
                    feasible = True
                    union |= matched
                    intersection &= matched
                return
            bit = remaining & -remaining
            i = bit.bit_length()-1
            rest = remaining ^ bit
            visit(rest,matched,syndrome)
            visit(rest & ~near[i],matched|bit,syndrome^signatures[i])

        visit(all_rows,0,0)
        if not feasible:
            return None
        known = all_rows ^ (union ^ intersection)
        return (sum(1<<take[i] for i in indices(known)),
                sum(1<<take[i] for i in indices(intersection)))

    def patch_candidates(self, cap):
        """Try incidence components at each site-degree threshold, then all connected sets."""
        if cap < 1:
            raise ValueError("positive row limit required")
        seen = set()
        size = len(self.rows)
        for degree in sorted({x.bit_count() for x in self.stars.values()}, reverse=True):
            adjacency = [self.neighbors(i,degree) for i in range(size)]
            remaining = (1<<size)-1
            while remaining:
                part = frontier = remaining & -remaining
                while frontier:
                    next_frontier = 0
                    for i in indices(frontier):
                        next_frontier |= adjacency[i]
                    frontier = next_frontier & ~part
                    part |= frontier
                remaining &= ~part
                if part.bit_count() <= cap and part not in seen:
                    seen.add(part)
                    yield part
        front = {1<<i for i in range(size)}
        for level in range(1,min(cap,size)+1):
            following = set()
            for part in front:
                if part not in seen:
                    yield part
                if level < cap:
                    available = 0
                    for i in indices(part):
                        available |= self.near[i]
                    following.update(part | (1<<j) for j in indices(available & ~part))
            front = following

    def decode(self, cap):
        known = ones = tests = 0
        for part in self.patch_candidates(cap):
            tests += 1
            result = self.consensus(part)
            if result is None:
                break
            fixed, marked = result
            if known & fixed & (ones ^ marked):
                break
            if not (fixed & ~known):
                continue
            known |= fixed
            ones |= marked
            if known.bit_count() < self.rank:
                continue
            system = ((self.rows[i], self.rhs[i]^((ones>>i)&1)) for i in indices(known))
            solved = solve_rows(system,len(self.names))
            if solved is None:
                break
            origin, kernel = solved
            basis = [v for v in kernel if v]
            if len(self.names)-len(basis) != self.rank:
                continue
            errors = sum((((a&origin).bit_count()%2)^b)<<i
                         for i,(a,b) in enumerate(zip(self.rows,self.rhs)))
            if any(self.near[i]&errors for i in indices(errors)) or len(basis)>2:
                break
            words = [origin]
            for v in basis:
                words.extend([w^v for w in words])
            actual = tuple(sum(1<<(self.names[i]-1) for i in indices(w)) for w in words)
            return PatchResult(actual,errors,known,tests)
        return PatchResult((),None,known,tests)


@dataclass
class PatchResult:
    words: tuple
    errors: int | None
    known: int
    tests: int
