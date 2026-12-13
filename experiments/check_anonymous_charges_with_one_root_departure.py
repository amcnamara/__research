"""Local flow controls and numbered preimages of single-departure charges."""
from itertools import combinations, product
from check_one_decisive_residue_across_separate_token_groups import Groups
from check_overlapping_partial_token_rows_on_both_marks import inputs, projected_fields
from check_the_real_capacity_interval_on_both_token_injections import compressed


class Hub(Groups):
    """A pair of half-lists per root sign. At most one leaves the root."""
    def add_lists(self, rng, split, half):
        assert not split
        self.begin = len(self.rows)
        self.leaves, self.order, self.prefixes = {}, {}, {}
        self.exclusions = {}
        self.out = {}
        for p, pool in enumerate(self.sites):
            for s, j in product((0, 1), range(15)):
                t = p, s, j
                if p:
                    order = tuple(rng.sample(pool+self.sites[0], len(pool)+43))
                else:
                    # Outside destinations form a whole prefix.
                    outside = [i for group in self.sites[1+j::2] for i in group] if j < 2 else []
                    rng.shuffle(outside)
                    order = tuple(outside + rng.sample(pool, 43))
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
                if not p and j < 2:
                    self.out[t] = pref[len(outside)-2]
        self.safety = []
        for a, b in combinations(self.out.values(), 2):
            self.safety.append(len(self.rows))
            self.put(0, (-a, -b, 3))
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

    def allocate(self, moves, extra, pins=None):
        """Match tokens into the specified pools. 'extra' counts positive spares."""
        src = {(j, s): [] for j in range(len(self.sites)) for s in (0,1)}
        assert set(moves) <= self.leaves.keys()
        for t in self.leaves:
            j = moves.get(t, t[0])
            assert set(self.sites[j]) <= self.leaves[t].keys()
            src[j,t[1]].append(t)
        x = [None]*self.nsites
        for i,b in (pins or {}).items():
            x[i] = b
        pos = {}
        for j, sites in enumerate(self.sites):
            goal = len(src[j,1])+extra.get(j, 0)
            assert len(src[j,1]) <= goal <= len(sites)-len(src[j,0])
            need = goal-sum(x[i] == 1 for i in sites)
            for i in sites:
                if x[i] is None:
                    x[i] = int(need > 0)
                    need -= x[i]
            assert need == 0
            for s in (0, 1):
                pos.update(zip(src[j,s], (i for i in sites if x[i] == s)))
        assert len(set(pos.values())) == len(self.leaves)
        return x, pos


def full(p, mark, first):
    from recover_token_rows_from_a_simple_conflict_neighborhood import recover, join
    from signed_directions_in_several_numbered_field_rows import propagate
    from signs_and_capacities_from_overlapping_token_lists import recover as prior
    t, ids, (perm, groups) = inputs(p, mark, 53117)
    assert len(ids) == p.nsites
    raw = projected_fields(t, ids, multiple=True)
    info = {}
    assert propagate(raw, ids, info) is None and info['reason'] == 'disconnected'
    assert all(len(raw[q]) == len(p.sites) for q in raw)
    meta = {}
    proof = recover(t, ids, p.L, meta)
    assert proof is not None and proof.bounds == (p.size,p.size+13)
    inv = {u:v for v,u in enumerate(perm[:2*p.n])}
    names = []
    for a,b in groups:
        u, = [inv[i] for i in a if i in inv]
        v, = [inv[i] for i in b if i in inv]
        assert u^v == 1
        j = u//2+1
        true = (u%2)^int(j in p.reversed_sites)
        names.append((j-6, true))
        assert len(a) == len(b) == (p.size+1 if j < 6+43 else 17)
    flip = names[0][1]^1
    assert proof.support == tuple((u,b^flip) for u,(_,b) in zip(ids,names,strict=True))
    index = {j:i for i,(j,_) in enumerate(names)}
    for s, side in enumerate(proof.rows):
        expected = {tuple(sorted((index[i],perm[2*x-1]) for i,x in leaves.items()))
                    for (_,b,_), leaves in p.leaves.items() if b == (s^flip)}
        assert set(side) == expected
    rows, values, verdict = join(proof,raw)
    assert verdict == ([p.size+13*(p.k^flip)] if mark == p.k else [])
    print('Received',p.k,mark,len(p.sites),len(t),ids[:3],sum(u not in inv for u in ids),
          sum(1-b for _,b in proof.support),meta,proof.bounds,proof.errors,values,verdict,flush=True)
    if first:
        assert prior(t,ids,p.L) is None
        print('Prior whole-component reader declined',flush=True)


def literal(p):
    initial = p.choices(p.size+13*p.k)
    assert p.score(p.k,*initial) == []
    misses = []
    m = len(p.sites)
    for s in (0,1):
        w = p.choices(p.size+14-15*s,duplicate=s)
        err = p.score(1-p.k,*w)
        assert err == [p.exclusions[0,(0,s,0),(0,s,1)]]
        misses.extend(err)
    print('Print',p.k,m,p.n,len(p.rows),p.L,'one erased collision',misses,flush=True)
    for j in range(1,m):
        # Double the contribution of j, in the reversed sign. The total
        # 15 + 2*7 is one unit below the previous lower limit of 30.
        x, pos = p.allocate({(j,0,t):0 for t in range(8)}, {j:8})
        assert sum(x[:43])+2*sum(1-x[i] for i in p.sites[j]) == 29
        err = p.score(1-p.k,x,pos)
        assert err and all(p.where[i] != 0 for i in err)
    # One erased outward restriction admits a previously impossible value.
    moves = {(0,1,0):1, (0,1,1):2, (2,0,0):0}
    moves.update({(1,0,t):0 for t in range(14)})
    x, pos = p.allocate(moves, {1:13})
    assert sum(x[:43])+sum(1-x[i] for i in p.sites[1]) == 14
    err = p.score(1-p.k,x,pos)
    assert [i for i in err if p.where[i] == 0] == [p.safety[-1]]
    print('Deleted departure exclusion',p.safety[-1],'all faults',err,flush=True)


def miniature():
    import numpy as np
    from check_prescribed_cubic_moments_from_written_matrix_rows import (
        small_layout, rows_of, syndrome, cube,
    )
    from recover_token_rows_from_a_simple_conflict_neighborhood import read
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
    for sign in (0,1):
        p = Hub(sign,reverse=1 if not sign else 2)
        literal(p)
        for mark in (1,0):
            full(p,mark,not sign and mark)
    literal(Hub(1,5,reverse=10))
