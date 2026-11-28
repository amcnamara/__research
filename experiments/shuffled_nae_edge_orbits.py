"""Compare uniformly shuffled and input-recovered schedules on the affine edge lift."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random

from nonlinear_nae_clause_orbits import row_holds, scramble
from signed_nae_clause_orbits import Parities, select_pair, torus


class EdgeLift:
    def __init__(self, rows):
        self.rows = rows
        self.degree = Counter(abs(x) for row in rows for x in row)
        self.edges, self.at, self.companion = [], {}, {}
        cores = {}
        for index, row in enumerate(rows):
            private = [abs(x) for x in row if self.degree[abs(x)] == 2]
            if len(private) == 2:
                a, = {abs(x) for x in row} - set(private)
                cores[index] = a, private
            else:
                u, = private
                self.companion[u] = index
        for core, (a, private) in cores.items():
            u,v = private
            first, second = self.companion[u], self.companion[v]
            b, = {abs(x) for x in rows[first]} - {a,u}
            assert {abs(x) for x in rows[second]} == {a,b,v}
            self.edges.append((core,first,second))
            self.at[core] = (core,a,b,u,v)
            self.at[first] = (core,a,b,u,None)
            self.at[second] = (core,a,b,v,None)
        assert len(self.at) == len(rows)

    def choice(self, index, dsu, private_pin_count, draw):
        row = self.rows[index]
        core,_,_,u,v = self.at[index]
        pairs = list(combinations(row, 2))
        known = [p for p in pairs if dsu.relation(*p) == 1]
        allowed = [p for p in pairs if dsu.relation(*p) != 0]
        if known or len(allowed) < 3:
            pool = known or allowed
            return (pool[0] if pool else None), "parity"
        if index == core and private_pin_count[u] == private_pin_count[v]:
            # Two pinned privates would already imply a parity in the core.
            assert private_pin_count[u] == 0
            return tuple(x for x in row if abs(x) != min(u,v)), "orbit"
        return allowed[draw(index)], "guess"

    def run(self, order, seed=0, reference=False, coins=None):
        rng, original_rng = Random(seed), Random(seed)
        draw = (lambda _: rng.randrange(3)) if coins is None else coins.__getitem__
        dsu, pins = Parities(self.degree), []
        private_pin_count, tails = Counter(), Counter()
        counts, processed = Counter(), set()
        trap = False

        def commit(index):
            nonlocal trap
            core,a,_,u,v = self.at[index]
            pair, why = self.choice(index,dsu,private_pin_count,draw)
            if reference:
                exact = select_pair(self.rows,pins,index,dsu,original_rng)
                assert exact == (pair,why), (index,exact,pair,why)
            counts[why] += 1
            if pair is None:
                assert trap
                return None
            assert dsu.oppose(*pair)
            pins.append(pair)
            processed.add(index)
            sites = set(map(abs,pair))
            for x in sites:
                if self.degree[x] == 2:
                    private_pin_count[x] += 1
            if index != core and core not in processed and sites == {a,u}:
                tails[core] += 1
                trap |= tails[core] == 2
            return sites

        if order == "recovered":
            for core,first,second in self.edges:
                sites = commit(core)
                selected = first if self.at[first][3] in sites else second
                other = second if selected == first else first
                assert commit(selected) and commit(other)
            assert counts["guess"] == 0
        else:
            for index in order:
                if commit(index) is None:
                    return None, counts
        word = {v: dsu.root(v)[1] for v in self.degree}
        assert len(processed) == len(self.rows) and not trap
        assert all(row_holds(row,word) for row in self.rows)
        return word, counts

    def graph_events(self, order, coins):
        position = {index: step for step,index in enumerate(order)}
        events = []
        for edge in self.edges:
            core,a,b,u,v = self.at[edge[0]]
            local = Parities((a,b,u,v))
            touches = Counter()
            tails = 0
            for index in sorted(edge,key=position.__getitem__):
                pair,_ = self.choice(index,local,touches,coins.__getitem__)
                assert pair and local.oppose(*pair)
                sites = set(map(abs,pair))
                touches.update(sites & {u,v})
                if index != core and position[index] < position[core]:
                    tails += sites == {a,self.at[index][3]}
                if tails == 2 or local.relation(a,b) is not None:
                    events.append((position[index],tails == 2,a,b))
                    break
        assert len(events) == len(self.edges)
        connected = Parities(self.degree)
        for _,trap,a,b in sorted(events):
            if trap and connected.relation(a,b) is None:
                return False
            if not trap:
                assert connected.oppose(a,b)
        return True


def source(size, orientation):
    rows, last = [], size**2
    for a,b in torus(size):
        i,j = divmod(a-1,size)
        if orientation == "one-way" and (i+j) % 2:
            a,b = b,a
        u,v = last+1,last+2
        last += 2
        rows.extend(((a,u,v),(a,b,-u),(a,b,-v)))
    return rows


def exact_edge():
    rows = [(1,3,4),(1,2,-3),(1,2,-4)]
    good = [dict(enumerate(bits,1)) for bits in product(range(2),repeat=4)
            if all(row_holds(r,dict(enumerate(bits,1))) for r in rows)]
    assert len(good) == 6
    transitions, marks = 0, Counter()

    def visit(order, pins, outside_at, step, tails, weight=Fraction(1,6)):
        nonlocal transitions
        if step == len(order):
            return Fraction(0)
        index = order[step]
        dsu = Parities(range(1,5))
        for p in pins:
            assert dsu.oppose(*p)
        if step >= outside_at:
            assert dsu.oppose(1,2)
        pairs = list(combinations(rows[index],2))
        known = [p for p in pairs if dsu.relation(*p) == 1]
        eligible = [p for p in pairs if dsu.relation(*p) != 0]
        choices = known or eligible
        if not known and len(eligible) == 3 and index == 0:
            visits = Counter(abs(x) for p in pins for x in p)
            if visits[3] == visits[4]:
                assert not visits[3]
                choices = [(1,3),(1,4)]
        assert choices
        failure = Fraction(0)
        for p in choices:
            transitions += 1
            new_pins = pins+[p]
            count = tails+int(index != 0 and 0 not in order[:step] and
                              {abs(x) for x in p} == {1, index+2})
            viable = any(all(row_holds(q,w) for q in new_pins) for w in good)
            assert viable == (count < 2)
            mass = weight / len(choices)
            if outside_at == 3 and dsu.relation(1,2) is None:
                updated = Parities(range(1,5))
                for q in new_pins:
                    assert updated.oppose(*q)
                if not viable or updated.relation(1,2) is not None:
                    marks[step+1,"link" if viable else "trap"] += mass
            failure += (visit(order,new_pins,outside_at,step+1,count,mass) if viable else 1)
        return failure / len(choices)

    rates = {order: visit(order,[],3,0,0) for order in permutations(range(3))}
    for order in rates:
        assert rates[order] == (Fraction(1,9) if order[-1] == 0 else 0)
        for outside_at in range(3):
            visit(order, [], outside_at, 0, 0)
    assert marks == {(1,"link"):Fraction(6,27),(2,"link"):Fraction(9,27),
                     (3,"link"):Fraction(11,27),(2,"trap"):Fraction(1,27)}
    print("Local transitions:",transitions,"rank weights over 27:",
          sorted((k,int(27*v)) for k,v in marks.items()))


def bounds():
    f = Fraction
    tail = [1,f(-2,3),f(-4,9),f(1,9)]
    power = [1]
    for _ in range(3):
        expanded = [0]*(len(power)+3)
        for i,a in enumerate(power):
            for j,b in enumerate(tail):
                expanded[i+j] += a*b
        power = expanded
    star = f(8,9)*sum(c*(f(1,i+2)-f(1,i+3)) for i,c in enumerate(power))
    assert star == f(860213,22733865)
    assert f(3,2)**3*f(11,12)**8*f(97,162)**2 < f(47,50)**8
    print("Isolated four-edge star failure probability:",star)


def native_controls():
    exact_edge()
    bounds()
    for mode in ("one-way","balanced"):
        for size in (4,6):
            rows = scramble(source(size,mode), size+17)
            lift, rng = EdgeLift(rows), Random(87)
            _, count = lift.run("recovered")
            assert count["orbit"] == len(lift.edges)
            failures = 0
            for trial in range(128):
                order = list(range(len(rows)))
                rng.shuffle(order)
                word, _ = lift.run(order,trial,reference=(size == 4 and trial < 3))
                failures += word is None
                coins = {i:rng.randrange(3) for i in order}
                assert (lift.run(order,coins=coins)[0] is not None) == lift.graph_events(order,coins)
                pos = {v:i for i,v in enumerate(order)}
                for c,d,e in lift.edges:
                    old, new = pos[c], max(pos[d],pos[e])
                    if old > new:
                        order[old], order[new] = order[new], order[old]
                assert lift.run(order,trial)[0] is not None
            print(mode,"torus",size,"uniform failed",failures,"of 128; repaired passed 128")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows",type=Path,help="JSON array of signed rows from the edge lift")
    args = parser.parse_args()
    if args.rows:
        rows = [tuple(row) for row in json.loads(args.rows.read_text())]
        word, counts = EdgeLift(rows).run("recovered")
        print(json.dumps({"word":word,"choices":counts,"native_loss":0}))
    else:
        native_controls()


if __name__ == "__main__":
    main()
