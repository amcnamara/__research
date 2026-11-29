"""Recover anonymous four-row charts by comparing full two-site completion sets."""

from collections import defaultdict, deque

from free_fiber_components_on_four_lifts import passing_word_by_components
from matching_errors_in_four_lift_quartets import ReceivedFourLift


class AnonymousQuartets:
    def __init__(self,rows):
        self.rows = tuple(tuple(row) for row in rows)
        links = defaultdict(set)
        scopes = set()
        for row in self.rows:
            if len(row)!=3 or any(type(x) is not int or x==0 for x in row):
                raise ValueError("expected proper signed ternary clauses")
            scope = tuple(sorted(map(abs,row)))
            if len(set(scope))<3 or scope in scopes:
                raise ValueError("a scope repeats a site or occurs twice")
            scopes.add(scope)
            for j,x in enumerate(scope):
                links[x].add(tuple(sorted((scope[j-1],scope[j-2]))))
        if not scopes:
            raise ValueError("the source is empty")
        classes = defaultdict(list)
        for x,link in links.items():
            classes[frozenset(link)].append(x)
        self.sites = {min(group):tuple(sorted(group)) for group in classes.values()}
        rep = {v:c for c,group in self.sites.items() for v in group}
        simple = {tuple(sorted(rep[v] for v in scope)) for scope in scopes}
        table = defaultdict(lambda:defaultdict(set))
        for scope in simple:
            for j,x in enumerate(scope):
                v,w = scope[j-1],scope[j-2]
                table[x][v].add(w)
                table[x][w].add(v)
        self.table = {x:{v:frozenset(z) for v,z in row.items()} for x,row in table.items()}
        self.root = min(self.sites)

    def force(self,other):
        root = self.root
        if other==root or len(self.sites[other])!=len(self.sites[root]):
            return None
        partner = {root:other,other:root}
        queue = deque([(root,other)])
        while queue:
            x,y = queue.popleft()
            left,right = self.table[x],self.table[y]
            if left.keys()!=right.keys() or any(left[v]&right[v] for v in left):
                return None
            buckets = defaultdict(list)
            for v in left:
                buckets[left[v],right[v],len(self.sites[v])].append(v)
            for (a,b,size),group in buckets.items():
                mirrors = buckets.get((b,a,size),())
                if len(group)!=len(mirrors):
                    return None
                if any(v in partner and partner[v] not in mirrors for v in group):
                    return None
                if len(group)==1:
                    v,w = group[0],mirrors[0]
                    if v==w or (w in partner and partner[w]!=v):
                        return None
                    if v not in partner:
                        partner[v],partner[w] = w,v
                        queue.append((v,w))
        if len(partner)!=len(self.sites):
            return None
        return tuple(sorted((v,w) for v,w in partner.items() if v<w))

    def charts(self):
        """One ordinary chart per completed pairing of equal-link classes."""
        for other in sorted(self.sites):
            classes = self.force(other)
            if classes is None:
                continue
            pairs = [pair for v,w in classes for pair in zip(self.sites[v],self.sites[w],strict=True)]
            try:
                received = ReceivedFourLift(self.rows,pairs)
            except ValueError:
                continue
            yield classes,received

    def passing_word(self):
        """Return the named source word and its literal loss from an unsigned valid chart."""
        for _,received in self.charts():
            try:
                word,stats = passing_word_by_components(received)
            except ValueError:
                continue
            if 12*stats["loss"]<=len(self.rows):
                return word,stats,received
        raise ValueError("no propagated chart gave the certified loss")
