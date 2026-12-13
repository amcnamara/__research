"""Rank the extendible marker/site projections of switched paired-row 3-CNFs.

Only the supplied clauses enter the public procedure. Every output is
verified on those clauses. Completeness and the count of projections are
promised on Paired (with optional pin on the marker copy).
"""
from collections import defaultdict
from math import comb

from a_first_public_pair_by_completing_an_unmarked_demand_sum import (
    check, orient_print, partition_tokens, subset,
)
from check_one_numbered_demand_support_by_two_independent_eliminations import tell
from compressed_public_address_on_a_verified_sat_assignment import Selector
from signs_and_capacities_from_overlapping_token_lists import align


def insert(tokens, allowed, sites):
    """Place each token by a direct move or one displacement."""
    dest, owner = {}, {}
    for token in tokens:
        free = next((x for x in sorted(allowed[token]) if x not in owner), None)
        if free is None:
            z = next(x for x in sites if x not in owner)
            free = next(x for x in sorted(allowed[token]) if z in allowed[owner[x]])
            prev = owner[free]
            dest[prev], owner[z] = z, prev
        dest[token], owner[free] = free, token
    check(len(dest) == len(owner) == len(tokens))
    return dest


def finish(rows, a):
    """Propagate the remaining prefix gates, dropping satisfied clauses."""
    while rows:
        left = []
        before = len(a)
        for row in rows:
            if any(a.get(abs(x)) == int(x > 0) for x in row):
                continue
            unknown = [x for x in row if abs(x) not in a]
            check(unknown)
            if len(unknown) == 1:
                x, = unknown
                a[abs(x)] = int(x > 0)
            else:
                left.append(row)
        check(not left or len(a) > before)
        rows = left


class PairedPublic:
    def __init__(self, clauses):
        self.clauses = tuple(map(tuple, clauses))
        rows, flip, data, pads, value, tags = orient_print(self.clauses, multiple=True)
        self.rows, self.flip, self.data, self.value = rows, flip, data, value
        self.names = {abs(x) for r in rows for x in r}
        check(self.names == set(range(1, len(self.names)+1)))
        self.eqs = {}
        for q, (eqs, _) in data.items():
            self.eqs[q] = {frozenset(e)-{-1}: e for e in eqs}
            check(len(eqs) == len(self.eqs[q]))
        blocks = self.eqs[3].keys()
        check(blocks and blocks == self.eqs[5].keys())
        support = set().union(*blocks)
        check(len(support) == sum(map(len, blocks)))
        rest = [r for r in rows if not any(abs(i) in tags for i in r)]
        self.fixed = tell(rest, dict.fromkeys(pads, 0))
        wires = defaultdict(list)
        for row in rest:
            inside = [x for x in row if abs(x) in support]
            outside = [x for x in row if abs(x) not in support and abs(x) not in pads]
            if len(inside) == len(outside) == 1:
                wires[abs(inside[0])].append((inside[0], outside[0]))
        self.marker, = [x for x, a in wires.items()
                        if len(a) == 2 and a[0] == tuple(-u for u in a[1])]
        copy = abs(wires[self.marker][0][1])
        self.offset, = (support & self.fixed.keys()) - {self.marker}
        self.sites = tuple(sorted(support-{self.marker, self.offset}))
        self.blocks = sorted(blocks, key=min)
        self.groups = [tuple(sorted(b & set(self.sites))) for b in self.blocks]
        private = self.names - set(pads) - support - tags - {copy}
        parts = partition_tokens(rest, private)
        self.dummy = private - parts.keys()

        roles, leaf = defaultdict(dict), {}
        ix = {v: j for j, v in enumerate(self.sites)}
        for v in self.sites:
            for d, lane in wires[v]:
                t = parts[abs(lane)]
                check(v not in roles[t] and abs(lane) not in leaf)
                roles[t][v] = int(d > 0)
                leaf[abs(lane)] = t, v, lane
        check(set(parts.values()) == roles.keys())
        n = len(self.sites)
        orientation, = align(n, [tuple((ix[v], b) for v, b in r.items())
                                for r in roles.values()])
        self.pos = {self.sites[i]: b for i, b in orientation}
        self.side = {}
        for t, row in roles.items():
            side, = {int(bit == self.pos[v]) for v, bit in row.items()}
            self.side[t] = side
        self.leaf = leaf
        self.dom = {t: set(r) for t, r in roles.items()}
        self.k = k = len(roles)//2
        check(k >= 6 and len(roles) == 2*k and sum(self.side.values()) == k)
        for side in (0, 1):
            holes = [x for t, s in self.side.items() if s == side
                     for x in set(self.sites)-self.dom[t]]
            check(all(len(row) == n-2 for row in self.dom.values()))
            check(len(holes) == len(set(holes)) == 2*k)

        contacts = []
        for r in rest:
            pair = [leaf[abs(x)] for x in r if abs(x) in leaf]
            if len(pair) != 2:
                continue
            (t, i, x), (u, j, y) = pair
            if t == u or i == j:
                continue
            check(x in r and y in r and any(abs(z) in pads for z in r))
            check(self.side[t] != self.side[u])
            contacts.append((t, i, u, j))
        self._read_conflicts(contacts)
        self.tails = {}
        for bit in (0, 1):
            if self.fixed.get(self.marker, bit) != bit:
                continue
            choices = []
            for block, group in zip(self.blocks, self.groups, strict=True):
                ok = set(range(len(group)+1))
                for q, eqs in self.eqs.items():
                    e = eqs[block]
                    c, = {e[v]*(2*self.pos[v]-1) % q for v in group}
                    check(c)
                    z = (e.get(-1, 0) + e.get(self.marker, 0)*bit
                         + e.get(self.offset, 0)*self.fixed[self.offset]
                         + sum(e[v]*(1-self.pos[v]) for v in group))
                    ok = {w for w in ok if (z+c*w) % q == 0}
                choices.append(sorted(ok))
            tail = [[int(k <= t <= n-k) for t in range(n+1)]]
            for g, opts in reversed(list(zip(self.groups, choices, strict=True))):
                last = tail[-1]
                tail.append([sum(comb(len(g), w)*last[s+w] for w in opts if s+w <= n)
                             for s in range(n+1)])
            self.tails[bit] = choices, tail[::-1]
        self.count = sum(t[0][0] for _, t in self.tails.values())

    def _read_conflicts(self, contacts):
        """The original paired printer uses one common destination permutation."""
        self.ban = ban = {}
        mate, shift = {}, {}
        for t, i, u, j in contacts:
            for a, b, v, w in ((t, u, i, j), (u, t, j, i)):
                check(mate.setdefault(a, b) == b)
                check(shift.setdefault((self.side[a], v), w) == w)
                check(ban.setdefault((a, v), (b, w)) == (b, w))
        check(len(ban) == len(self.leaf))

    def projection(self, index):
        """Rank indexes marker and demand bits, before token or field choices."""
        if not 0 <= index < self.count:
            return None
        for bit, (choices, tail) in self.tails.items():
            if index < tail[0][0]:
                break
            index -= tail[0][0]
        a, total = {self.marker: bit}, 0
        for i, (g, opts) in enumerate(zip(self.groups, choices, strict=True)):
            for w in opts:
                ways = comb(len(g), w)*tail[i+1][total+w]
                if index < ways:
                    bits, index = subset(g, w, index)
                    a.update((v, b ^ (1-self.pos[v])) for v, b in bits.items())
                    total += w
                    break
                index -= ways
            else:
                raise ValueError("empty suffix")
        check(index == 0 and self.k <= total <= len(self.sites)-self.k)
        return a

    def place(self, a, *, ignore_pairs=False):
        """ignore_pairs is for a diagnostic comparing independent matches."""
        dest = {}
        for sign in (1, 0):
            tokens = sorted(t for t in self.dom if self.side[t] == sign)
            sites = [v for v in self.sites if (a[v] == self.pos[v]) == sign]
            blocked = {} if ignore_pairs else dict(self.ban[t, v] for t, v in dest.items())
            allowed = {t: self.dom[t].intersection(sites)-{blocked.get(t)} for t in tokens}
            dest.update(insert(tokens, allowed, sites))
        return dest

    def unrank(self, index):
        projection = self.projection(index)
        if projection is None:
            return None
        a = self.fixed | projection
        dest = self.place(a)
        for x, (t, i, lane) in self.leaf.items():
            a[x] = int(lane > 0) ^ int(dest[t] == i)
        for q, (_, basis) in self.data.items():
            values = a | {-1: 1}
            for g in sorted(k for k in self.value if len(k) == q):
                v = 0
                if g in basis:
                    e = basis[g]
                    check(e[g] == 1)
                    v = -sum(c*values[j] for j, c in e.items() if j != g) % q
                values[g] = v
                for j, color in self.value[g].items():
                    a[j] = int(v == color)
        a.update(dict.fromkeys(self.dummy, 0))
        finish(self.rows, a)
        check(a.keys() == self.names)
        word = {v: b ^ self.flip.get(v, 0) for v, b in a.items()}
        check(all(any(word[abs(i)] == int(i > 0) for i in r) for r in self.clauses))
        return word


def public(clauses, index=0):
    try:
        return PairedPublic(clauses).unrank(index)
    except (AssertionError, KeyError, ValueError, StopIteration, IndexError, TypeError):
        return None


def addresses(clauses, index=0):
    rows = tuple(map(tuple, clauses))
    word = public(rows, index)
    return None if word is None else tuple(Selector(word, rows, s) for s in (0, 1))
