"""Exact multiplicities on the paired public formula, without the producer's order.

Classify the columns participating in simultaneous forbidden events. After
committing those events, two disjoint-hole rook counts suffice. All inputs
to Ranked are received signed triples. Counts are for the paired promise.
"""
from collections import Counter
from functools import cache
from math import comb, factorial, perm, prod

from public_addresses_from_disconnected_demands_with_paired_exclusions import (
    PairedPublic, Selector, check, finish,
)


@cache
def rook(p, k, x, y):
    """k distinct rows to p sites. x miss one, y miss two, all holes disjoint."""
    check(0 <= x and 0 <= y and x+2*y <= p and x+y <= k <= p)
    return sum((-1)**(a+b)*comb(x, a)*comb(y, b)*2**b*perm(p-a-b, k-a-b)
               for a in range(x+1) for b in range(y+1))


@cache
def avoid(s, d):
    """Bijections of s objects avoiding d specified disjoint pairs."""
    return sum((-1)**i*comb(d, i)*factorial(s-i) for i in range(d+1))


@cache
def bindings(s, r, g, e):
    """Of s partner columns, g came from untouched mixed rows. Place all s."""
    return sum(comb(r, i)*comb(e, s-g-i)*avoid(s, i)
               for i in range(max(0, s-g-e), min(r, s-g)+1))


@cache
def one_side(p, k, w, a, b, removed):
    """Sum over deleting 'removed' of the a single and b double rows."""
    return sum(comb(a, i)*comb(b, removed-i)*rook(p, k, a-i+w, b-removed+i)
               for i in range(max(0, removed-b), min(removed, a)+1))


@cache
def paired(p, n, k, q, m, a, b, c, d):
    """Exact count for the stated disjoint holes and partner contact structure.

    k remaining row pairs, p and n free destinations, q directed contacts.
    m hole pairs retain one destination of each sign. Among positive-only
    rows, a retain one, b two. The corresponding negative counts are c,d.
    """
    empty = k-a-b-c-d-m
    check(empty >= 0 and p >= k and n >= k and m <= q <= min(p, n))
    if n < p or (n == p and (a, b) < (c, d)):
        return paired(n, p, k, q, m, c, d, a, b)
    total = 0
    for s in range(min(k, q)+1):
        ways = 0
        for r in range(max(0, s-k+m), min(m, s)+1):
            for g in range(max(0, s-r-q+m), min(m-r, s)+1):
                factor = comb(m, r)*comb(m-r, g)*bindings(s, r, g, q-m)
                if not factor:
                    continue
                w = m-r-g
                rest = 0
                for i in range(max(0, s-r-c-d-empty), min(a+b, s-r)+1):
                    left = s-r-i
                    minus = sum(comb(empty, left-j)*one_side(n-s, k-s, w, c, d, j)
                                for j in range(max(0, left-empty), min(left, c+d)+1))
                    rest += one_side(p-s, k-s, w, a, b, i)*minus
                ways += factor*rest
        total += (-1)**s*ways
    check(total >= 0)
    return total


def signature(pos, neg, rows, shift):
    """rows lists the two disjoint omitted sites of each still active pair."""
    types = Counter((sum(x in pos for x in row), sum(x in neg for x in row))
                    for row in rows)
    q = sum(shift[x] in neg for x in pos)
    return (len(pos), len(neg), len(rows), q, types[1, 1],
            types[1, 0], types[2, 0], types[0, 1], types[0, 2])


def place_by_rank(pos, neg, holes, shift, rank):
    """Unrank a pair at a time in explicit lexicographic order, from either end."""
    size = paired(*signature(pos, neg, holes, shift))
    check(0 <= rank < size)
    reverse = 2*rank >= size
    if reverse:
        rank = size-1-rank
    result = []
    for j, row in enumerate(holes):
        for x in sorted(pos.difference(row), reverse=reverse):
            for y in sorted(neg.difference(row), reverse=reverse):
                if shift[x] == y:
                    continue
                count = paired(*signature(pos-{x}, neg-{y}, holes[j+1:], shift))
                if rank < count:
                    break
                rank -= count
            else:
                continue
            break
        else:
            raise ValueError("missing paired branch")
        result.append((x, y))
        pos, neg = pos-{x}, neg-{y}
    check(rank == 0)
    return result


def recover_order(u):
    """Read a path of field groups, adjacent two-site holes and a terminal cycle."""
    inside = {x: j for j, g in enumerate(u.groups) for x in g}
    local = [[] for _ in u.groups]
    crossing, pairs, shift = {}, {}, {}
    used = set()
    for t in sorted(u.dom):
        if u.side[t] == 0:
            continue
        y, = {u.ban[t, x][0] for x in u.dom[t]}
        check(u.dom[t] == u.dom[y])
        pairs[t, y] = pair = tuple(sorted(set(u.sites)-u.dom[t]))
        for v in u.dom[t]:
            target = u.ban[t, v][1]
            check(shift.setdefault(v, target) == target)
        a, b = pair
        g, h = inside[a], inside[b]
        check(not used.intersection(pair))
        used.update(pair)
        if g == h:
            local[g].append(pair)
        else:
            check((g, h) not in crossing)
            crossing[g, h], crossing[h, g] = a, b
    check(all(shift[a] == b and shift[b] == a for a, b in pairs.values()))
    check(len(shift) == len(set(shift.values())) == len(u.sites))
    spare = set(u.sites)-used
    check(len(spare) == 13)
    cycle = [min(spare)]
    for _ in range(12):
        cycle.append(shift[cycle[-1]])
    check(set(cycle) == spare and shift[cycle[-1]] == cycle[0])
    root, = [j for j, g in enumerate(u.groups) if len(g) == 43]
    path, order, close = [], [], {}
    j = root
    while True:
        check(j not in path)
        part = [crossing[j, path[-1]]] if path else []
        path.append(j)
        for pair in sorted(local[j]):
            part.extend(pair)
        nxt = [v for w, v in crossing if w == j and v not in path]
        if nxt:
            last, = nxt
            part.append(crossing[j, last])
        else:
            part.extend(cycle)
        check(set(part) == set(u.groups[j]))
        order.extend(part)
        close[len(order)] = j
        if not nxt:
            break
        j = last
    check(len(path) == len(u.groups) and len(order) == len(inside))
    check({frozenset(order[i:i+2]) for i in range(0, 2*u.k, 2)}
          == set(map(frozenset, pairs.values())))
    return tuple(order), close, pairs, shift


START = (0, 0, 0, 0, 0, 0, 0)


def advance(k, i, state, x, allowed):
    """Append a bit. Keep one pending pair or an open path in the cycle."""
    group, total, mixed, previous, paired_total, first, contacts = state
    group, total = group+x, total+x
    if allowed is not None:
        if group not in allowed:
            return None
        group = 0
    if i < 2*k:
        if i % 2:
            mixed += int(previous != x)
            previous = 0
        else:
            previous = x
        if i+1 == 2*k:
            paired_total = total
    else:
        if i == 2*k:
            first = x
        else:
            contacts += previous*(1-x)
        previous = x
    return group, total, mixed, previous, paired_total, first, contacts


def terminal(k, state):
    group, total, m, last, p, first, e = state
    check(group == 0 and (p-m) % 2 == 0)
    if not k <= total <= k+13:
        return None
    b = (p-m)//2
    q = m+e+last*(1-first)
    return total, 2*k+13-total, k, q, m, 0, b, 0, k-b-m


class Suffix:
    def __init__(self, k, allowed):
        self.k = k
        self.rules = [allowed.get(i+1) for i in range(2*k+13)]
        levels = [{START: 0}]
        for i, rule in enumerate(self.rules):
            nxt = {}
            for state in levels[-1]:
                for x in (0, 1):
                    v = advance(k, i, state, x, rule)
                    if v is not None:
                        nxt[v] = 0
            levels.append(nxt)
        for state in levels[-1]:
            args = terminal(k, state)
            if args is not None:
                levels[-1][state] = paired(*args)
        for i in reversed(range(len(self.rules))):
            for state in levels[i]:
                levels[i][state] = sum(levels[i+1].get(advance(k, i, state, x, self.rules[i]), 0)
                                       for x in (0, 1))
        self.levels = levels
        self.count = levels[0][START]

    def choose(self, rank):
        check(0 <= rank < self.count)
        state, pattern = START, []
        for i, rule in enumerate(self.rules):
            left = self.levels[i+1].get(advance(self.k, i, state, 0, rule), 0)
            bit = int(rank >= left)
            if bit:
                rank -= left
            pattern.append(bit)
            state = advance(self.k, i, state, bit, rule)
        return tuple(pattern), rank


class Ranked:
    def __init__(self, clauses):
        u = self.received = PairedPublic(clauses)
        self.order, close, self.pairs, self.shift = recover_order(u)
        self.tables = {bit: Suffix(u.k, {i: choices[j] for i, j in close.items()})
                       for bit, (choices, tail) in u.tails.items() if tail[0][0]}
        self.placements = sum(t.count for t in self.tables.values())
        self.factor = (1 << len(u.dummy))*prod(
            len(g) for g in u.value if g not in u.data[len(g)][1])
        self.count = self.factor*self.placements

    def unrank(self, index):
        """Marker, site word, joint placements and independent completion digits."""
        if not 0 <= index < self.count:
            return None
        u = self.received
        rank, digits = divmod(index, self.factor)
        for mark, table in self.tables.items():
            if rank < table.count:
                break
            rank -= table.count
        bits, j = table.choose(rank)
        pos = {x for x, b in zip(self.order, bits, strict=True) if b}
        neg = set(self.order)-pos
        selected = place_by_rank(pos, neg, tuple(self.pairs.values()), self.shift, j)
        dest = {t: v for tokens, sites in zip(self.pairs, selected, strict=True)
                for t, v in zip(tokens, sites, strict=True)}
        a = dict(u.fixed)
        a[u.marker] = mark
        for x in self.order:
            a[x] = u.pos[x] ^ int(x in neg)
        for x, (t, i, lane) in u.leaf.items():
            a[x] = int(lane > 0) ^ int(dest[t] == i)
        for q, (_, basis) in u.data.items():
            values = a | {-1: 1}
            for g in sorted(key for key in u.value if len(key) == q):
                if g in basis:
                    e = basis[g]
                    check(e[g] == 1)
                    v = -sum(c*values[h] for h, c in e.items() if h != g) % q
                else:
                    digits, v = divmod(digits, q)
                values[g] = v
                for x, color in u.value[g].items():
                    a[x] = int(v == color)
        for x in sorted(u.dummy):
            digits, a[x] = divmod(digits, 2)
        check(digits == 0)
        finish(u.rows, a)
        check(a.keys() == u.names)
        word = {x: b ^ u.flip.get(x, 0) for x, b in a.items()}
        check(all(any(word[abs(x)] == int(x > 0) for x in r) for r in u.clauses))
        return word

    def addresses(self, index):
        word = self.unrank(index)
        if word is None:
            return None
        return tuple(Selector(word, self.received.clauses, s) for s in (0, 1))
