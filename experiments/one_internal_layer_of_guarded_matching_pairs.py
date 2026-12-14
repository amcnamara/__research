"""One high tested ancestor per lower tested flag. Prefix witnesses plus parity."""

from collections import defaultdict
from itertools import combinations, product

from implication_pair_selection import solve_binary
from one_guard_readouts_by_binary_group_products import accepts
from terminal_pairs_on_ordered_unary_guard_forests import Forest, branches, hash_family
from unary_chains_with_disjoint_quadratic_readouts import values


class Layers:
    def __init__(self, guards, tests):
        self.f = Forest(guards)
        self.guards, self.tests = guards, tests
        self.pairs, self.tag, self.mate = [], {}, {}
        tested = 0
        for j, (b, m, pairs) in enumerate(tests):
            if b or m:
                raise ValueError("expected pure pairs")
            self.pairs.append([])
            for p, q in pairs:
                for side, v in enumerate((p, q)):
                    if not 0 <= v < len(guards) or tested >> v & 1:
                        raise ValueError("expected disjoint endpoints")
                    tested |= 1 << v
                    self.tag[v] = (j, min(p, q), side)
                self.mate[p], self.mate[q] = q, p
                if self.f.live[p] and self.f.live[q]:
                    self.pairs[j].append((p, q))
        self.high = {}
        for v in self.tag:
            other = (self.f.path[v] & tested) ^ (1 << v)
            if other.bit_count() > 1:
                raise ValueError("three tested positions on one positive path")
            self.high[v] = other.bit_length()-1 if other else v

    def plans(self, colors):
        """Guess low witnesses, optional spare edges and saturated high rows."""
        k = len(self.pairs)
        tag = {v: ((j, colors[name]), side) for v, (j, name, side) in self.tag.items()}
        inherited = {v: tag[self.high[v]] for v in self.tag}
        lows, highs = defaultdict(list), defaultdict(list)
        menus = []
        for j, pairs in enumerate(self.pairs):
            for p, q in pairs:
                if self.high[p] == p and self.high[q] == q:
                    highs[tag[p][0]].append((p, q))
                else:
                    lows[j, inherited[p], inherited[q]].append((p, q))
            menu = [('low', key) for key in lows if key[0] == j]
            menu.extend(('spare', key) for key in highs if key[0] == j)
            if any(key[0] == j for key in highs):
                menu.append(('rigid', j))
            menus.append(menu)
        for plan in product(*menus):
            forced = {t for action, key in plan if action == 'low' for t in key[1:]}
            both = {key for key, side in forced if (key, 1-side) in forced}
            # At least one endpoint of every spare is unforced by the low choices.
            if any(key in both for action, key in plan if action == 'spare'):
                continue
            slots = []
            require = {}
            for action, key in plan:
                if action == 'low':
                    slots.append((action, key[0], lows[key]))
                elif action == 'spare':
                    slots.append((action, key[0], highs[key]))
                else:
                    rigid = sorted(t for t in both if t[0] == key)
                    if len(rigid) % 2 == 0 or any(t not in highs for t in rigid):
                        break
                    for t in rigid:
                        for side in (0, 1):
                            require[t, side] = 2*len(slots)+side
                        slots.append(('rigid', key, highs[t]))
            else:
                assert len(slots) <= 2*k
                roles = [sorted([e[i] for e in pairs], key=self.f.rank.__getitem__)
                         for _, _, pairs in slots for i in (0, 1)]
                yield slots, roles, {v: require[t] for v, t in inherited.items() if t in require}

    def prefixes(self, slots, groups, links):
        """Each endpoint occurs in only one group. Its positive name is v+1."""
        clauses = []
        keep = list(groups)
        present = list(map(set, groups))
        for i, group in enumerate(groups):
            if slots[i//2][0] == 'low':
                # Remove unavailable ancestors *before* imposing prefix closure.
                keep[i] = [v for v in group if v not in links or self.high[v] in present[links[v]]]
                clauses.extend((-v-1, self.high[v]+1) for v in keep[i] if v in links)
            if not keep[i]:
                return None
            clauses.extend((-q-1, p+1) for p, q in zip(keep[i], keep[i][1:]))
        for group, other in combinations(keep, 2):
            clauses.extend((-p-1, -r-1) for p in group for r in other
                           if self.f.blocks(p, r) or self.f.blocks(r, p))
        for s, (action, _, _) in enumerate(slots):
            right = set(keep[2*s+1])
            earlier = []
            best = None
            for p in keep[2*s]:
                clauses.append((p+1, p+1 if best is None else best+1))
                q = self.mate[p]
                if q not in right:
                    continue
                if action == 'rigid':
                    # If p is included, avoid the later right end for every earlier pair.
                    for r in earlier:
                        clauses.append((-p-1, -max(q, r, key=self.f.rank.__getitem__)-1))
                earlier.append(q)
                if best is None or self.f.rank[q] < self.f.rank[best]:
                    best = q
            if best is None:
                return None
            clauses.append((best+1, best+1))
        ones = solve_binary(len(self.guards), clauses)
        if ones is None:
            return None
        return [next(e for e in pairs if all(v+1 in ones for v in e)
                     and e[0] in keep[2*i] and e[1] in keep[2*i+1])
                for i, (_, _, pairs) in enumerate(slots)]

    def recover(self, slots, chosen):
        w = 0
        for (action, _, _), pair in zip(slots, chosen):
            if action in ('low', 'rigid'):
                for v in pair:
                    w |= self.f.path[self.high[v]]
        # Disjointness means that a spare only changes its own high row.
        for action_to_add in ('spare', 'low'):
            for (action, j, _), pair in zip(slots, chosen):
                if action == action_to_add and not (values([self.tests[j]], w) & 1):
                    for v in pair:
                        w |= self.f.path[v]
        assert accepts(self.guards, [], w)
        assert values(self.tests, w) == (1 << len(self.tests))-1
        return w

    def solve(self, stats=None):
        k = len(self.tests)
        if stats is not None:
            stats.update(colors=0, plans=0, prefixes=0)
        if not k:
            return 0
        if not all(self.pairs):
            return None
        n = len(self.guards)
        for colors in hash_family(n, 3*k):
            if stats is not None:
                stats["colors"] += 1
            for slots, roles, links in self.plans(colors):
                if stats is not None:
                    stats["plans"] += 1
                for digest in hash_family(n, len(roles)):
                    for groups in branches(self.f, roles, digest):
                        if stats is not None:
                            stats["prefixes"] += 1
                        chosen = self.prefixes(slots, groups, links)
                        if chosen is not None:
                            if stats is not None:
                                stats.update(slots=[a for a, _, _ in slots], chosen=chosen)
                            return self.recover(slots, chosen)
        return None
