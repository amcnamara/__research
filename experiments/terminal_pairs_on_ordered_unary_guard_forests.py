"""Select one terminal pair per test under unary guarded activation."""

from collections import defaultdict
from itertools import combinations, product

from implication_pair_selection import solve_binary
from one_guard_readouts_by_binary_group_products import accepts
from unary_chains_with_disjoint_quadratic_readouts import values


class Forest:
    """Order the positive trees to reverse blocker order, with heavy children last."""

    def __init__(self, guards):
        n = len(guards)
        self.parents = set()
        self.block = [None]*n
        self.live = [True]*n
        self.path = [0]*n
        self.level = [0]*n
        self.traces = [()]*n
        children = [[] for _ in guards]
        roots = defaultdict(list)
        sizes = [1]*n
        for i in reversed(range(n)):
            m, b = guards[i]
            if b not in (0, 1) or m < 0 or m.bit_count() > 1 or m and not i < m.bit_length()-1 < n:
                raise ValueError("expected unary guards reading strictly later flags")
            self.path[i] = 1 << i
            if m:
                j = m.bit_length()-1
                self.parents.add(j)
                if not b:
                    children[j].append(i)
                    self.live[i] = self.live[j]
                    self.path[i] |= self.path[j]
                    self.level[i] = self.level[j]
                    self.block[i] = self.block[j]
                    continue
                self.block[i] = j
                self.level[i] = 1+self.level[j]
            else:
                self.live[i] = bool(b)
            roots[self.level[i]].append(i)

        heavy = [None]*n
        for i, kids in enumerate(children):
            if kids:
                sizes[i] += sum(sizes[c] for c in kids)
                heavy[i] = max(kids, key=sizes.__getitem__)
        levels = []
        self.rank = [0]*n
        for d in range(len(roots)):
            row = []
            if d:
                roots[d].sort(key=lambda i: -self.rank[self.block[i]])
            for root in roots[d]:
                self.traces[root] = (root,)
                stack = [root]
                while stack:
                    p = stack.pop()
                    self.rank[p] = len(row)
                    row.append(p)
                    if heavy[p] is None:
                        continue
                    for c in [heavy[p]] + [c for c in children[p] if c != heavy[p]]:
                        stack.append(c)
                        self.traces[c] = self.traces[p] + (() if c == heavy[p] else (c,))
            levels.append(row)
        self.order = [i for row in levels[::2]+levels[1::2][::-1] for i in row]
        for j, i in enumerate(self.order):
            self.rank[i] = j

    def blocks(self, r, p):
        j = self.block[r]
        return j is not None and self.path[p] >> j & 1


def hash_family(n, h):
    width = (n-1).bit_length()
    shift = width-(4*h*h-1).bit_length()
    if shift <= 0:
        yield list(range(n))
    else:
        for a in range(1, 1 << width, 2):
            yield [((a*i) % (1 << width)) >> shift for i in range(n)]


def laminar_choices(buckets):
    """One trace profile per role, pruning nonlaminar columns immediately."""
    h = len(buckets)
    # Iterative DFS on the profile rows. A column is the set of roles touching a mark.
    stack = [(0, (0,)*h, ())]
    while stack:
        i, columns, chosen = stack.pop()
        if i == h:
            yield chosen
            continue
        for profile, group in buckets[i].items():
            new = tuple(s | ((1 << i) if j in profile else 0)
                        for j, s in enumerate(columns))
            if not any(a & b and a & ~b and b & ~a for a, b in combinations(new, 2)):
                stack.append((i+1, new, chosen+(group,)))


def branches(f, roles, digest):
    signatures = []
    for role in roles:
        groups = defaultdict(list)
        for v in role:
            q = f.block[v]
            mark = None if q is None else (len(f.traces[q])-1, digest[f.traces[q][-1]])
            groups[mark].append(v)
        signatures.append(groups)
    for marks in product(*signatures):
        buckets = []
        for role, mark in enumerate(marks):
            groups = defaultdict(list)
            for v in signatures[role][mark]:
                path = f.traces[v]
                profile = frozenset(j for j, m in enumerate(marks)
                                    if m is not None and m[0] < len(path)
                                    and digest[path[m[0]]] == m[1])
                groups[profile].append(v)
            buckets.append(groups)
        yield from laminar_choices(buckets)


def prefix_word(f, groups, mate):
    """Each positive literal v+1 means the prefix includes terminal v."""
    clauses = []
    for group in groups:
        clauses.extend((p+1, -q-1) for p, q in zip(group, group[1:]))
    for group, other in combinations(groups, 2):
        clauses.extend((-p-1, -r-1) for p in group for r in other
                       if f.blocks(p, r) or f.blocks(r, p))
    for left, right in zip(groups[::2], groups[1::2]):
        eligible = set(right)
        best = None
        for p in left:
            # Include p, or include the earliest mate of an earlier left endpoint.
            clauses.append((p+1, p+1 if best is None else best+1))
            q = mate[p]
            if q in eligible and (best is None or f.rank[q] < f.rank[best]):
                best = q
        if best is None:
            return None
        clauses.append((best+1, best+1))
    ones = solve_binary(len(f.order), clauses)
    if ones is None:
        return None
    word = 0
    for left, right in zip(groups[::2], groups[1::2]):
        eligible = set(right)
        p = next(v for v in left if v+1 in ones and mate[v] in eligible and mate[v]+1 in ones)
        word |= f.path[p] | f.path[mate[p]]
    return word


def terminal_word(guards, tests, stats=None):
    f = Forest(guards)
    mate = {}
    roles = []
    seen = set()
    for constant, mask, pairs in tests:
        if constant or mask:
            raise ValueError("expected pure quadratic tests")
        roles.extend([[], []])
        for p, q in pairs:
            for v in (p, q):
                if v in seen or v in f.parents or not 0 <= v < len(guards):
                    raise ValueError("each endpoint must be terminal and used once")
                seen.add(v)
            if f.live[p] and f.live[q]:
                mate[p] = q
                roles[-2].append(p)
                roles[-1].append(q)
    if stats is not None:
        stats.update(hashes=0, profiles=0)
    if not roles:
        return 0
    if not all(roles):
        return None
    for role in roles:
        role.sort(key=f.rank.__getitem__)
    for digest in hash_family(len(guards), len(roles)):
        if stats is not None:
            stats["hashes"] += 1
        for groups in branches(f, roles, digest):
            if stats is not None:
                stats["profiles"] += 1
            word = prefix_word(f, groups, mate)
            if word is not None:
                assert accepts(guards, [], word) and values(tests, word) == (1 << len(tests))-1
                return word
    return None
