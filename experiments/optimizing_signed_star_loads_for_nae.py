"""Recognize hidden signed stars, decode via Boost blossom, and score raw NAE."""

from collections import Counter, deque
from functools import partial
from itertools import combinations, product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from high_girth_near_parity_gap import girth
from joint_residual_controls import matching_graph, unpack
from regular_sector_spectral_sampler import loss


def pair(a, b):
    return (a, b) if a < b else (b, a)


def coefficients(rows):
    weights = Counter()
    for row in rows:
        for a, b in combinations(row, 2):
            weights[pair(abs(a)-1, abs(b)-1)] += 1 if (a < 0) == (b < 0) else -1
    return {p: w for p, w in weights.items() if w}


def geometries(adj, seed):
    f = min(adj[seed])
    near = adj[seed] & adj[f]
    for other in [None, *sorted(near)]:
        left = frozenset(({seed, f} | near) - {other})
        right = frozenset(({seed} | adj[seed]) - (left - {seed}))
        queue = deque([(seed, frozenset((left, right)))])
        assigned = {}
        valid = True
        while queue and valid:
            i, groups = queue.popleft()
            if i in assigned:
                valid = assigned[i] == groups
                continue
            assigned[i] = groups
            for c in groups:
                if any(v not in adj[u] for u, v in combinations(c, 2)):
                    valid = False
                    break
                for j in c - {i}:
                    second = frozenset({j} | (adj[j] - c))
                    queue.append((j, frozenset((c, second))))
        if valid:
            cliques = {c for part in assigned.values() for c in part if len(c) > 1}
            covers = Counter(pair(i, j) for c in cliques for i, j in combinations(c, 2))
            target = {pair(i, j) for i in assigned for j in adj[i]}
            if set(covers) == target and set(covers.values()) == {1}:
                yield cliques


def fit(c, weights):
    c = sorted(c)
    pairs = list(combinations(c, 2))
    observed = {p: weights.get(p, 0) for p in pairs}
    best = None
    for pivot in c:
        gauge = {i: (-1 if i != pivot and observed[pair(i, pivot)] < 0 else 1) for i in c}
        for scale in {0} | {abs(v) for v in observed.values()}:
            distance = sum(abs(observed[i,j]-scale*gauge[i]*gauge[j]) for i, j in pairs)
            if best is None or distance < best[0]:
                best = distance, scale, gauge
    return best


def recover(n, weights):
    adj = [set() for _ in range(n)]
    for i, j in weights:
        adj[i].add(j)
        adj[j].add(i)
    remaining = {i for i in range(n) if adj[i]}
    model = []
    while remaining:
        seed = min(remaining)
        choices = [[fit(c, weights) for c in groups] for groups in geometries(adj, seed)]
        if not choices:
            return None
        best = min(choices, key=lambda fits: sum(f[0] for f in fits))
        model.extend(best)
        remaining.difference_update(i for _, _, gauge in best for i in gauge)
    return model


def match_model(model, solver):
    factors = []
    contacts = Counter()
    for _, scale, gauge in model:
        d = len(gauge)
        # Local active count is the number of negative literals in this encoding;
        # the symmetric target has the same value at h and d-h.
        values = [scale*((2*h-d)**2-d)//2 for h in range(d+1)]
        factors.append(({v: int(s < 0) for v, s in gauge.items()}, values))
        contacts.update(gauge.keys())
    for v, degree in contacts.items():
        if degree == 1:
            factors.append(({v: 0}, [0, 0]))
    graph = matching_graph(0, Counter(), factors)
    return unpack(graph, solver(graph))


BLOSSOM = r"""
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/maximum_weighted_matching.hpp>
#include <iostream>
#include <vector>
int main(){
    using namespace boost;
    using G=adjacency_list<vecS,vecS,undirectedS,no_property,property<edge_weight_t,long long>>;
    int n,m; std::cin>>n>>m; G g(n);
    for(int i=0;i<m;++i){int u,v; long long w;std::cin>>u>>v>>w;add_edge(u,v,w,g);}
    std::vector<G::vertex_descriptor> mate(n);
    maximum_weighted_matching(g,make_iterator_property_map(mate.begin(),get(vertex_index,g)));
    for(int i=0;i<n;++i) if(mate[i]!=graph_traits<G>::null_vertex() && i<int(mate[i]))
        std::cout<<i<<" "<<mate[i]<<"\n";
}
"""


def blossom(exe, graph):
    _, start, n, edges, _ = graph
    reward = 1 + 2*sum(map(abs, edges.values()))
    lines = [f"{n} {len(edges)}"]
    for (i, j), cost in edges.items():
        lines.append(f"{i} {j} {reward*((i >= start)+(j >= start))-cost}")
    result = run([exe], input="\n".join(lines), text=True, capture_output=True, check=True, timeout=30)
    return [tuple(map(int, line.split())) for line in result.stdout.splitlines()]


def print_groups(root_edges, rng, switched_sites=False):
    n = len(root_edges)
    relabel = list(range(n))
    rng.shuffle(relabel)
    flips = {i: rng.choice((-1, 1)) for i in range(n)}
    rows = []
    for v in sorted({u for edge in root_edges for u in edge}):
        incident = [relabel[i] for i, endpoints in enumerate(root_edges) if v in endpoints]
        signs = {i: flips[i] if switched_sites else rng.choice((-1, 1)) for i in incident}
        for triple in combinations(incident, 3):
            orient = rng.choice((-1, 1))
            row = [(i+1)*signs[i]*orient for i in triple]
            rng.shuffle(row)
            rows.append(tuple(row))
    rng.shuffle(rows)
    return rows


def optimize_controls(solver, rng):
    checked = frustrated = 0
    for base, trials in [(list(combinations(range(4), 2)), 16), (list(combinations(range(5), 2)), 16)]:
        n = len(base)
        for trial in range(trials):
            rows = print_groups(base, rng, switched_sites=(trial == 0))
            pairs = coefficients(rows)
            model = recover(n, pairs)
            assert model is not None and not sum(cost for cost, _, _ in model)
            energy, word = match_model(model, solver)
            best = min(loss(x, rows) for x in range(1 << n))
            assert 4*loss(word, rows) == 4*best == len(rows)+energy
            frustrated += best > 0
            checked += 1 << n
    assert frustrated

    size = 4
    torus = []
    for i in range(size):
        for j in range(size):
            p = i*size+j
            torus.extend([(p, i*size + (j+1) % size), (p, ((i+1) % size)*size+j)])
    rows = print_groups(torus, rng, switched_sites=True)
    model = recover(len(torus), coefficients(rows))
    assert model and len(model) == size**2 and not sum(cost for cost, _, _ in model)
    energy, word = match_model(model, solver)
    assert loss(word, rows) == 0 and energy == -len(rows)
    index = {pair(*edge): k for k, edge in enumerate(torus)}
    squares = []
    for i in range(size):
        for j in range(size):
            corners = [i*size+j, i*size+(j+1) % size,
                       ((i+1) % size)*size+(j+1) % size, ((i+1) % size)*size+j]
            squares.append({index[pair(corners[t], corners[(t+1) % 4])] for t in range(4)})
    assert all(any(i in block and j not in block for block in squares)
               for i, j in combinations(range(len(torus)), 2))
    return checked, frustrated, len(rows), len(torus)


def fitting_controls():
    sites = tuple(range(4))
    pairs = list(combinations(sites, 2))
    cases = 0
    for values in product((-2, 0, 1), repeat=len(pairs)):
        observed = dict(zip(pairs, values))
        reported, _, _ = fit(sites, observed)
        exact = min(sum(abs(observed[i,j]-scale*sgn[i]*sgn[j]) for i, j in pairs)
                    for tail in product((-1, 1), repeat=3) for sgn in [(1, *tail)] for scale in (0, 1, 2))
        assert exact <= reported <= 7*exact
        cases += 1
    return cases


def sparse_fixture(n, rng):
    neighbors = [set() for _ in range(n)]
    scopes = []
    for _ in range(25000):
        triple = tuple(rng.sample(range(n), 3))
        if any(len(neighbors[i]) >= 8 for i in triple):
            continue
        valid = True
        for i, j in combinations(triple, 2):
            if j in neighbors[i] or neighbors[i] & neighbors[j] or any(neighbors[k] & neighbors[j] for k in neighbors[i]):
                valid = False
                break
        if valid:
            scopes.append(triple)
            for i, j in combinations(triple, 2):
                neighbors[i].add(j)
                neighbors[j].add(i)
    return scopes


def floor_controls(rng):
    n = 128
    scopes = sparse_fixture(n, rng)
    assert girth(scopes) > 8
    rows = [[(i+1)*rng.choice((-1, 1)) for i in scope] for scope in scopes]
    actual = coefficients(rows)
    floor = sum(max(0, d-2) for d in Counter(i for c in scopes for i in c).values())
    assert floor >= 3*len(rows)-2*n > 0 and recover(n, actual) is None
    # Compete with a sparse sub-template and a full model of different support.
    selected, visits = [], Counter()
    for row in rows:
        c = {abs(v)-1 for v in row}
        if all(visits[i] < 2 for i in c):
            selected.append(fit(c, actual))
            visits.update(c)
    for trial in range(30):
        candidates = selected
        if trial:
            vertices = list(range(20))
            root = rng.sample(list(combinations(vertices, 2)), n)
            candidates = [fit([e for e, ends in enumerate(root) if v in ends], actual)
                          for v in vertices if sum(v in edge for edge in root) >= 2]
        predicted = {}
        for _, scale, gauge in candidates:
            for i, j in combinations(gauge, 2):
                assert pair(i,j) not in predicted
                predicted[pair(i,j)] = scale*gauge[i]*gauge[j]
        error = sum(abs(actual.get(key,0)-predicted.get(key,0)) for key in actual.keys() | predicted.keys())
        assert error >= floor
    return len(rows), floor


def near_clique_controls():
    n = 5
    rows = [(1,-2,3),(-1,4,5)]
    base = list(combinations(range(1, 2*n+1), 3))
    table = coefficients(base+rows)
    assert len(table) == (2*n)*(2*n-1)//2 and set(table.values()) == {2*n-3, 2*n-2, 2*n-1}
    for word in range(1 << n):
        best = min(loss(word | extra << n, base+rows) for extra in range(1 << n))
        assert best == loss(word, rows) + 2*len(list(combinations(range(n), 3)))


def main():
    rng = Random(904131)
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "weighted")
        run(["c++", "-O2", "-std=c++17", "-I/opt/homebrew/include", "-x", "c++", "-", "-o", exe],
            input=BLOSSOM, text=True, check=True)
        words, frustrated, rows, sites = optimize_controls(partial(blossom, exe), rng)
    fits = fitting_controls()
    sparse, floor = floor_controls(rng)
    near_clique_controls()
    print(f"32 hidden signed instances, {words} native words, {frustrated} positive optima; "
          f"torus {sites} sites / {rows} clauses, all {sites*(sites-1)//2} pair relations variable.")
    print(f"Exact gauges compared on {fits} weighted cliques; 30 error tests on {sparse} rows, "
          f"certified coefficient error floor {floor}; near-uniform clique checked on every old word.")


if __name__ == "__main__":
    main()
