"""Check arbitrary port placements, projected half-cliques, signed ranks and native words."""

from itertools import chain, combinations, permutations
from math import comb
from random import Random

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, PermissionHost, truth
from signed_span_programs_on_fixed_graph_permissions import (
    PermissionClique, half_clique_on_ports, in_span, leaf_ports, matching_switch,
)
from witness_pencils import gf_mul


def has_clique(adj, target):
    """Generic bit-set clique search, using greedy colouring upper bounds."""
    def search(pool, need):
        if not need:
            return True
        order = []
        fresh = pool
        colour = 0
        while fresh:
            colour += 1
            independent = fresh
            while independent:
                bit = independent & -independent
                v = bit.bit_length()-1
                order.append((v,colour))
                fresh ^= bit
                independent &= fresh & ~adj[v]
        for v,bound in reversed(order):
            if bound < need:
                break
            if search(pool & adj[v],need-1):
                return True
            pool ^= 1 << v
        return False
    return search((1 << len(adj))-1,target)


def forest_checks():
    edges = tuple(combinations(range(6),2))
    counts = [0]*7
    opened = 0
    for word in range(1 << len(edges)):
        support = {e for i,e in enumerate(edges) if word >> i & 1}
        touched = {v for e in support for v in e}
        ports = leaf_ports(6,support)
        leaves = {a for a,b in ports}
        assert len(leaves) == len(ports) and not leaves & {b for a,b in ports}
        assert len(leaves)*2 >= len(touched)
        assert all(tuple(sorted(e)) in support for e in ports)
        counts[len(touched)] += 1
        opened += len(ports)
    return counts,opened


def source_word(r, word):
    edges = tuple(combinations(range(r),2))
    for choice in combinations(range(r),r//2):
        if all(word >> i & 1 for i,(a,b) in enumerate(edges) if a in choice and b in choice):
            extras = tuple(0 if a not in choice else 1 if b not in choice else 2 for a,b in edges)
            return (*choice,*extras)
    return None


def projection_checks():
    rng = Random(3033)
    decisions = sockets = positive = equations = 0
    for r,n in ((4,36),(6,90)):
        p = comb(r,2)
        shuffled = list(range(n))
        rng.shuffle(shuffled)
        for centers in (1,3,p):
            ports = [(shuffled[i],shuffled[p+i%centers]) for i in range(p)]
            projected = half_clique_on_ports(n,r,ports)
            zero = projected.graph(0)
            for i,(u,v) in enumerate(ports):
                delta = [a ^ b for a,b in zip(zero,projected.graph(1 << i))]
                assert delta[u] == 1 << v and delta[v] == 1 << u
                assert sum(d.bit_count() for d in delta) == 2
                sockets += 1
            trials = range(1 << p) if r == 4 else (
                0,1,(1 << p)-1,*(rng.randrange(1 << p) for _ in range(24)))
            for word in trials:
                choice = source_word(r,word)
                adj = projected.graph(word)
                assert has_clique(adj,n//2) == (choice is not None)
                if choice is not None:
                    vertices = projected.witness(choice)
                    assert len(vertices) == n//2
                    assert all(adj[a] >> b & 1 for a,b in combinations(vertices,2))
                    if r == 4 and word in (1,7,63):
                        network = CliqueNetwork(n,n//2)
                        bits = network.evaluate({v+1 for v in vertices})
                        assert all(sum(truth(bits,x) for x in row) == 1 for row in network.rows)
                        assert all(not bits[bit] or adj[a-1] >> (b-1) & 1
                                   for bit,(a,b) in zip(network.edge_bits,network.edges))
                        equations += len(network.rows)
                    positive += 1
                decisions += 1
    return decisions, sockets, positive, equations


def extensions(program, modulus):
    degree = modulus.bit_length()-1

    def coordinates(vector, scalar):
        values = [gf_mul(v,scalar,modulus) for v in vector]
        return [v >> k & 1 for v in values for k in range(degree)]

    target, rows = program
    return coordinates(target,1), [(label,coordinates(vector,1 << k))
                                   for label,vector in rows for k in range(degree)]


def switch_checks():
    ranks = dets = descent = star = 0
    rng = Random(3033)
    for n,prime in ((2,3),(2,5),(2,7),(3,257),(3,65537)):
        perms = tuple(permutations(range(n)))
        masks = [sum(1 << (n*i+j) for i,j in enumerate(p)) for p in perms]
        signs = [(-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2)) for p in perms]
        for attempt in range(100):
            weights = [[rng.randrange(1,prime) for j in range(n)] for i in range(n)]
            coefficients = []
            for p,sign in zip(perms,signs):
                value = sign
                for i,j in enumerate(p):
                    value = value*weights[i][j] % prime
                coefficients.append(value)
            sound = True
            for x in range(1 << (n*n)):
                wanted = any(m & ~x == 0 for m in masks)
                value = sum(w for w,m in zip(coefficients,masks) if m & ~x == 0) % prime
                dets += 1
                if bool(value) != wanted:
                    sound = False
                    break
            if sound:
                break
        else:
            raise AssertionError("could not fix simultaneous weights")
        program = matching_switch(weights)
        decisions = []
        for x in range(1 << (n*n)):
            wanted = any(m & ~x == 0 for m in masks)
            decisions.append(in_span(program,x,prime))
            assert decisions[-1] == wanted
            ranks += 1
        # Removing the negative literals of the whole first row: guess its used edge.
        first_row = (1 << n)-1
        for x,wanted in enumerate(decisions):
            assert any(x >> j & 1 and decisions[(x & ~first_row) | 1 << j] for j in range(n)) == wanted
            star += 1
    small = extensions(matching_switch([[1,1],[1,2]],minus_one=1),0b111)
    assert len(small[1]) == 2*(2*2**3+2**2)
    for x in range(16):
        assert in_span(small,x,2) == (x & 9 == 9 or x & 6 == 6)
        descent += 1
    return ranks,dets,descent,star


def native_options():
    rows = words = negative = 0
    for n,ports in ((4,((0,3),(2,3))),(6,((2,4),(0,1)))):
        project = PermissionClique(n,[(0,1)],lambda x,y:True,((0,0),(0,1)),ports)
        host = PermissionHost(n,n//2)
        for word in range(4):
            adj = project.graph(word)
            graph = [adj[a-1] >> (b-1) & 1 for a,b in host.network.edges]
            assert has_clique(adj,n//2) == bool(word)
            if not word:
                negative += 1
                continue
            for j in range(2):
                if word >> j & 1:
                    chosen = project.witness([j])
                    bits = host.lift({v+1 for v in chosen})
                    bits.extend([0]*(3*len(graph)))
                    pins = list(host.printed_permissions(graph))
                    assert old_loss(chain(host.clauses,pins),bits) == 0
                    rows += len(host.clauses)+len(pins)
                    words += 1
    return words,rows,negative


if __name__ == "__main__":
    print("all support sizes and assigned port counts",forest_checks(),flush=True)
    print("raw projected decisions, unique ports, complete witnesses, first-stage rows",
          projection_checks(),flush=True)
    print("signed rank decisions, determinant checks, F4/F2 descents and star removals",
          switch_checks(),flush=True)
    print("literal full words, original printed rows, negative graph endpoints",native_options())
