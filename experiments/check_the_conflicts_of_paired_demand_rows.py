"""Recover paired lists with a forbidden partner at every destination."""
from itertools import combinations, product
from check_one_decisive_residue_across_separate_token_groups import Groups
from check_overlapping_partial_token_rows_on_both_marks import inputs, projected_fields


class Paired(Groups):
    """Partnered opposite rows, each missing exactly two sites."""
    def add_lists(self, rng, split, half):
        assert not split
        self.begin = len(self.rows)
        self.leaves, self.order, self.prefixes = {}, {}, {}
        self.exclusions = {}
        self.remote = {}
        self.shift = [i^1 for i in range(2*self.size)]+list(range(2*self.size+1,self.nsites))+[2*self.size]
        for p, pool in enumerate(self.sites):
            for s, j in product((0, 1), range(15)):
                t = p, s, j
                a = 2*(15*p+j)
                order = tuple(rng.sample([i for i in range(self.nsites)
                                          if i not in (a,a+1)], self.nsites-2))
                leaf = {i: self.new(0) for i in order}
                self.leaves[t], self.order[t] = leaf, order
                pref = self.prefixes[t] = []
                x = leaf[order[0]]
                for i in order[1:-1]:
                    y, z = leaf[i], self.new(0)
                    for row in ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3)):
                        self.put(0, row)
                    pref.append(z)
                    x = z
                self.put(0, (x, leaf[order[-1]], 3))
                self.put(0, (-x, -leaf[order[-1]], 3))
                for i, hit in leaf.items():
                    self.put(0, (-hit, (6+i) if s else -(6+i), 3))
        for (p,s,j), leaf in self.leaves.items():
            if not s:
                continue
            partner = self.leaves[p,0,j]
            for i,x in leaf.items():
                self.remote[p,j,i] = len(self.rows)
                self.put(0, (-x, -partner[self.shift[i]], 3))
        for i in range(self.nsites):
            for s in (0, 1):
                for a, b in combinations((t for t in self.leaves if t[1] == s and i in self.leaves[t]), 2):
                    self.exclusions[i, a, b] = len(self.rows)
                    self.put(0, (-self.leaves[a][i], -self.leaves[b][i], 3))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        self.L = 2*self.n+7*len(self.rows)
        self.m = ((64*self.L-1).bit_length()+1)//2*2
        assert self.m <= half and (self.n+len(self.rows)) % 2 == 1
        assert len(set(self.order.values())) == len(self.order)

    def assign(self,x):
        """Match the positive tokens, then avoid the extra partners."""
        import networkx as nx
        pos = {}
        for b in (1,0):
            ts = [t for t in self.leaves if t[1]==b]
            g = nx.Graph()
            for p,s,j in ts:
                partner = None if b else self.shift[pos[p,1,j]]
                for i in self.leaves[p,s,j]:
                    if x[i]==b and i != partner:
                        g.add_edge((p,s,j),i)
            matching = nx.bipartite.maximum_matching(g,top_nodes=ts)
            pos.update({t:matching[t] for t in ts})
        return pos


def physical(p):
    x = [int(j<15+13*p.k*(r==0)) for r,sites in enumerate(p.sites) for j,_ in enumerate(sites)]
    pos = p.assign(x)
    assert p.score(p.k,x,pos)==[]
    # Exchange two negative token *names* until they hit a forbidden pair.
    for t,i in list(pos.items()):
        if not t[1]:
            continue
        u = (t[0],0,t[2])
        location = p.shift[i]
        for v,j in list(pos.items()):
            if not v[1] and j==location and pos[u] in p.leaves[v]:
                new = pos.copy()
                new[v],new[u] = pos[u],pos[v]
                misses = p.score(p.k,x,new)
                if len(misses)==1:
                    assert misses==[p.remote[t[0],t[2],i]]
                    print('All clauses',p.k,len(p.sites),p.n,len(p.rows),p.L,
                          'lone failure after swap',misses,'contacts',len(p.remote),flush=True)
                    return
    raise AssertionError('no lone failure')


def full(p,beta):
    from signs_and_capacities_from_overlapping_token_lists import (
        lists_and_constraints, recover as certify,
    )
    from recover_token_rows_from_a_simple_conflict_neighborhood import neighborhoods
    from two_neighborhoods_for_anonymous_demand_capacity import intersections,join
    from numbered_token_components_across_distinct_demand_sites import Span
    from signed_directions_in_several_numbered_field_rows import propagate
    tables, ids, (perm, classes) = inputs(p,beta,3129)
    eq = projected_fields(tables,ids,multiple=True)
    assert propagate(eq,ids,{}) is None
    def compare(arcs,active,equations):
        # Same untyped active roles, without rerunning the propagation.
        assert not lists_and_constraints(arcs,active,Span())
        assert not neighborhoods(arcs,active,Span())
        print('Previous lists and closed neighborhoods empty',len(active),flush=True)
        return intersections(arcs,active,equations)
    stats = {}
    found = certify(tables,ids,p.L,stats,row_finder=compare)
    assert found is not None
    inv = {v:u for u,v in enumerate(perm[:2*p.n])}
    sites = []
    for a,b in classes:
        i, = [inv[u] for u in a if u in inv]
        j, = [inv[u] for u in b if u in inv]
        assert i^j==1
        site = i//2+1
        assert len(a)==len(b)==p.size+int(site-6>=2*p.size)
        sites.append((site-6, (i%2)^int(site in p.reversed_sites)))
    flip = 1-sites[0][1]
    assert found.support == tuple((i,s^flip) for i,(_,s) in zip(ids,sites,strict=True))
    index = {i:j for j,(i,s) in enumerate(sites)}
    for r,rows in enumerate(found.rows):
        assert set(rows) == {tuple(sorted((index[i], perm[2*v-1]) for i,v in dest.items()))
                          for (_,s,_),dest in p.leaves.items() if s==(r^flip)}
    named, values, good = join(found,eq)
    assert good == ([p.size+13*(p.k^flip)] if beta==p.k else [])
    print('Shuffled',p.k,beta,len(tables),ids[:3],sum(u not in inv for u in ids),
          sum(1-b for _,b in found.support),stats,found.bounds,values,good,flush=True)
    return ids,eq,found

def miniature():
    import numpy as np
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        small_layout, rows_of, syndrome, cube,
    )
    from two_neighborhoods_for_anonymous_demand_capacity import read
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2,u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        log = {}
        b = read(rows,syndrome(rows,word),m.marker,m.t,log)
        assert b == word[m.marker] and log["miniature",][1-b]["reason"] == "binary"
        answers.append(b)
    print("Binary entrance",len(rows),m.t,answers,flush=True)


if __name__ == '__main__':
    miniature()
    p = Paired(0,3,reverse=2)
    physical(p)
    ids, raw, cert = full(p,1)
    ids2, other, check = full(p,0)
    assert (ids,cert)==(ids2,check)
    physical(Paired(1,4,reverse=5))
    physical(Paired(0,5,reverse=10))
