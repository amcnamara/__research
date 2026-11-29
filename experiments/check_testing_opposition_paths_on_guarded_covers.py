"""Confirm all adjacency slots and all cost transfers, including outside the four tested types."""

from random import Random
from itertools import product
from local_terms_on_guarded_matching_covers import MacroCover, source_clauses
from named_incidence_queries_on_guarded_covers import (
    Incidences, IndexedGuard, PacketIncidences, exact_minimum, hidden_cover, opposite_cycle, verify_opposition)
from check_named_incidence_queries_on_guarded_covers import loss
from testing_opposition_paths_on_guarded_covers import OppositionPaths,round_first_shores


def controls():
    adjacencies = rounds = 0
    s = 4
    for mode,opt in (("planted",0),("independent",102),("four protected types",103)):
        c = hidden_cover(32,s,mode=="planted",Random(11))
        if mode == "four protected types":
            protected = hidden_cover(32,s,True,Random(20))
            for j in (0,1,3,4):
                c[j] = protected[j]
        oracle = Incidences(c)
        rows = source_clauses(c)
        assert exact_minimum(c)[0] == opt
        assert len(MacroCover(c).ball((0,),None,old_only=True)) == len(rows)+3*s
        if mode != "independent":
            assert all(not opposite_cycle(oracle,d,start) for d,start in product(range(1,s+1),range(s)))
        paths = OppositionPaths(oracle)
        graph = [set() for _ in range(paths.vertices)]
        for h,(a,b,_) in enumerate(rows[:-s]):
            shift = 1 ^ int(a<0) ^ int(b<0)
            middle = 2*s+2*h
            route = [abs(a)-1,middle]+([middle+1] if shift else [])+[abs(b)-1]
            for v,u in zip(route,route[1:]):
                graph[v].add(u)
                graph[u].add(v)
        for v,neighbors in enumerate(graph):
            slots = range(paths.degree if v<2*s else 3)
            actual = set()
            for i in slots:
                before = oracle.reads
                u = paths.neighbor(v,i)
                assert oracle.reads-before <= 1
                if u is not None:
                    actual.add(u)
                adjacencies += 1
            assert actual == neighbors
        cycle,certificate = paths.exact_certificate()
        assert bool(certificate) == (mode != "planted")
        if certificate:
            assert all(w in graph[v] for v,w in zip(cycle,cycle[1:]+cycle[:1],strict=True))
            assert len(set(cycle)) == len(cycle) and len(cycle)%2==1 and verify_opposition(rows,certificate)
        min_opp = len(rows)
        for xy in range(1<<(2*s)):
            disagreements = [((xy>>(abs(a)-1)&1)^(xy>>(abs(b)-1)&1)) != (1^(a<0)^(b<0)) for a,b,_ in rows]
            min_opp = min(min_opp,sum(disagreements[:-s]))
            value,w = round_first_shores(rows,s,xy)
            assert 4*value <= sum(disagreements) and loss(rows,w)==value
            rounds += 1
        assert min_opp >= 4*opt-s
        if mode == "four protected types":
            assert min_opp == 479
            adapter = IndexedGuard(oracle)
            native = PacketIncidences(s,len(c),adapter.ordinal,adapter.sorted_packet)
            assert OppositionPaths(native).exact_certificate() == (cycle,certificate)
        print(mode,"old minimum",opt,"retained opposition minimum",min_opp,"odd cycle length",len(cycle))
    print(adjacencies,"named adjacency slots and",rounds,"complete signed-shore roundings")


if __name__ == "__main__":
    controls()
