"""Check a whole-tuple SAT point on the signed 42-cell input and original numerical cutoff."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_positive_probes_and_cyclic_ports_on_the_original_sat_verifier import cyclic_rows, forced_odd_triangles
from check_two_damaged_sites_on_the_numbered_compact_sat_source import outer_input
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_a_common_sat_point_from_two_received_matching_words import (
    ProjectionCounts, TuplePointMenu, folded_bounds, projection_counts, selected_mass,
)
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from projected_clause_labels_on_the_compact_sat_source import (
    collision_limits, complete_from_local_labels, complete_from_tuple_points, power_enclosure,
)
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from rainbow_matchings_in_the_compact_sat_source import printed_rows


def matching_control():
    # Exhaust all maximum choices on small regular graphs, including odd order.
    count = 0
    for graph in nx.graph_atlas_g():
        if not graph or not nx.is_connected(graph) or len(set(dict(graph.degree()).values())) != 1:
            continue
        if min(dict(graph.degree()).values()) == 0:
            continue
        edges = list(graph.edges)
        size = len(nx.max_weight_matching(graph,maxcardinality=True))
        choices = [set(e for pair in pick for e in pair) for pick in combinations(edges,size)]
        covers = [s for s in choices if len(s) == 2*size]
        for s in covers:
            assert any(s|t == set(graph) for t in covers)
            count += 1
    print("regular-graph maximum matching covers",count,flush=True)


def literal_cylinders(menu, source, u):
    """Three visible digits; the other u-3 tags repeat the third scope with the same domain."""
    rng = Random(681243)
    by_scope = {}
    for row in source:
        scope = tuple(sorted(map(abs,row)))
        by_scope.setdefault(scope,row)
    names, addresses, rows = {}, {}, []
    common = next(v for v in menu.model.sites if menu.tables[0].word[v] != menu.tables[1].word[v]
                  and all(v not in s for fs in menu.failed for s in fs))
    second = next(s for s in by_scope if common in s)
    full_domain = (1 << 512)-1
    for k,table in enumerate(menu.tables):
        failed = min(menu.failed[k])
        difference = local_word(failed,table.word) ^ table.labels[failed]
        assert difference.bit_count() == 1
        target = failed[difference.bit_length()-1]
        alternative = next(s for s in by_scope if target in s and s != failed
                           and ((table.labels[s] >> s.index(target))&1) == table.word[target])
        for bank,s in enumerate((failed,alternative)):
            scopes = (s,second,failed)
            corners = [local_word(scope,{abs(lit):int(lit<0) for lit in by_scope[scope]}) for scope in scopes]
            domain = sum(1<<i for i in range(512)
                         if all(((i >> (3*j))&7) != bad for j,bad in enumerate(corners)))
            assert domain.bit_count() == 7**3
            points = [sum(t.labels[scope] << (3*j) for j,scope in enumerate(scopes)) for t in menu.tables]
            assert points[0] != points[1] and all((domain>>x)&1 for x in points)
            # The left mask reads the same named site in both banks. Its sign reverses.
            first_bit = (table.labels[failed] >> failed.index(target))&1
            forced = sum(1<<i for i in range(512)
                         if ((i >> s.index(target))&1) != (first_bit^bank)) & domain
            assert 0 < forced < domain <= full_domain and not (forced >> points[k])&1
            for _ in range(15):
                outside = rng.getrandbits(512) & domain
                outside = (outside | (1 << points[1-k])) & ~(1 << points[k])
                pair = []
                for mask in (outside, outside ^ forced):
                    canonical = min(mask,domain^mask)
                    key = scopes,canonical
                    site = names.setdefault(key,3+len(names))
                    addresses[site] = (scopes,canonical)
                    pair.append(site if canonical == mask else -site)
                assert len({abs(v) for v in pair}) == 2
                rows.append(((k+1)*(-1 if bank else 1), *pair))
    # Connect the two source pivots by a third, with an active fresh literal per row.
    join = max(addresses)+1
    cursor = join+1
    leaves = []
    for j in range(30):
        if j < 2:
            left = abs(rows[30*j][1])
        else:
            left = cursor
            cursor += 1
            addresses[left] = None
        right = cursor
        cursor += 1
        addresses[right] = None
        leaves.append(right)
        rows.append((join if j < 15 else -join,left,right))

    branches = Counter()
    @cache
    def full_point(scopes):
        full = scopes + (scopes[-1],)*(u-3)
        point = menu.point(full)
        branches[menu.choice(full)] += 1
        assert len(point) == u and len(set(point[2:])) == 1
        return point[:3]

    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        printed, switch = transformed([cl for block in blocks for cl in block],rng)
        observed = {abs(switch[v]): None if a is None else (*a,int(switch[v] < 0))
                    for v,a in addresses.items()}
        fresh = [switch[v] for v in leaves]
        prices = []
        for table in menu.tables:
            word,cost = complete_from_local_labels(printed,table.labels,observed,fresh_true_literals=fresh)
            assert word.keys() == {abs(v) for cl in printed for v in cl}
            assert cost.failed_rows == literal_score(printed,word)
            prices.append(cost.failed_rows)
        word,cost = complete_from_tuple_points(printed,full_point,observed,fresh_true_literals=fresh)
        assert word.keys() == {abs(v) for cl in printed for v in cl}
        assert cost.failed_rows == literal_score(printed,word) == 0
        assert prices == [15,15] and cost.failed_rows < Fraction(45*3,16) < min(prices)
        print("supported full-arity cylinder",u,decorated,"clauses/names/fixed/fixed/selected",
              len(printed),len(word),*prices,cost.failed_rows,flush=True)
    assert set(branches) == {0,1} and len(names) == 120


def multinomial_control(counts):
    denominator = 25*counts.sites
    for k,kernel in enumerate(counts.diagonal):
        transitions = [(i-1,j-1,s) for i,r in enumerate(kernel) for j,s in enumerate(r) if s]
        for u in range(1,6):
            exact = 0
            for path in product(transitions, repeat=u):
                x,y,w = 0,0,1
                for dx,dy,m in path:
                    x += dx
                    y += dy
                    w *= m
                if (x>0) == k and (y>0) == k:
                    exact += w
            first,last = selected_mass(kernel,k,u,denominator,terms=u)
            assert first <= Fraction(exact,denominator**u) <= last


def price_control(counts):
    d = counts.sites*25
    assert d == 85050 and all(sum(map(sum,k)) == 85034 for k in counts.diagonal)
    assert counts.diagonal[0] == ((6,24,0),(24,84942,16),(0,16,6))
    assert counts.diagonal[1] == tuple(tuple(reversed(row)) for row in reversed(counts.diagonal[0]))
    needed,_,_ = collision_limits()
    c = Fraction(85034,d)
    assert power_enclosure(c,36822,128)[0] > needed > power_enclosure(c,36823,128)[1]
    mixed = Fraction(counts.mixed,d)
    assert 2*power_enclosure(c,40507,128)[0] > needed
    cap = 2*power_enclosure(c,40508,128)[1] + 2*power_enclosure(mixed,40508,128)[1]
    assert cap < needed
    relaxed_square = 4*c/(1+c)**2
    for u in (1565707538,1565707539):
        lo,hi = power_enclosure(relaxed_square,u-1,112)
        if u == 1565707538:
            assert c*c*lo > needed**2
        else:
            assert c*c*hi < needed**2
    for u in (36745,36823,37000,37500,38000):
        collision,bias4,price = folded_bounds(counts,u)
        if u < 38000:
            assert price[1] < Fraction(3,32)
        else:
            assert price[0] > Fraction(3,32)
        assert collision[1]-collision[0] < Fraction(1,10**10)
        print("full repeated loss",u,"collision",tuple(map(float,collision)),"fourth",float(bias4),
              "transferred price",tuple(map(float,price)),flush=True)


def received_checks():
    for decorated in (False,True):
        printed = outer_input(decorated)
        menu,source,layout,mapping = TuplePointMenu.from_numbered(printed)
        assert layout == decorated
        counts = projection_counts(menu)
        for table in menu.tables:
            assert menu.model.consensus(table.labels) == ((3400,2,0),table.word,2)
            word = _physical_word(printed,source,layout,mapping,table.word,2)
            assert word.keys() == {abs(v) for cl in printed for v in cl}
            assert literal_score(printed,word) == 2
        print("numbered input",layout,len(printed),len(source),counts,flush=True)
        price_control(counts)
        if not decorated:
            multinomial_control(counts)
            literal_cylinders(menu,source,37500)


def two_joined_copies():
    graph = nx.Graph()
    for base in (0,42):
        graph.add_edges_from((x+base,y+base) for x,y in forced_odd_triangles().edges)
        graph.remove_edge(6+base,9+base)
    graph.add_edges_from(((6,51),(48,9)))
    assert nx.is_connected(graph) and len(nx.max_weight_matching(graph,maxcardinality=True)) == 40
    q,triples,_ = cyclic_rows(graph)
    raw,_ = transformed(printed_rows(q,triples),Random(459310))
    for decorated in (False,True):
        _,_,blocks = print_native(raw,decorated)
        numbered,_ = transformed([cl for block in blocks for cl in block],Random(459411+decorated))
        menu,source,layout,mapping = TuplePointMenu.from_numbered(numbered)
        counts = projection_counts(menu)
        d,n = menu.tables[0].deficiency,counts.sites
        assert (d,n) == (4,6804)
        owner = {e:v for (v,_),option in menu.tables[0].cells.options.items() for e in option.triples}
        cells = menu.tables[0].cells
        site_owner = {name:owner[i] for i,core in enumerate(cells.model.source.cores) for name in core.sites}
        missed = []
        for faults,table in zip(menu.failed,menu.tables,strict=True):
            bad_cells = {v for v,m in Counter(owner[e] for e in table.selected).items() if m == 10}
            assert all(len({site_owner[x] for x in s}) == 1 for s in faults)
            assert bad_cells == {site_owner[s[0]] for s in faults} and len(bad_cells) == d
            missed.append(bad_cells)
            word = _physical_word(numbered,source,layout,mapping,table.word,d)
            assert word.keys() == {abs(v) for cl in numbered for v in cl} and literal_score(numbered,word) == d
        assert missed[0].isdisjoint(missed[1])
        assert sum(menu.tables[0].word[v] != menu.tables[1].word[v] for v in menu.model.sites) >= 6*d
        a = ((3*d,12*d,0),(12*d,25*n-54*d,8*d),(0,8*d,3*d))
        assert counts.diagonal == (a,tuple(tuple(reversed(row)) for row in reversed(a)))
        mixed_cap = 625*(n-4*d)
        gram = ((625*n-336*d,625*n-400*d,mixed_cap), (625*n-400*d,625*n-336*d,mixed_cap),
                (mixed_cap,mixed_cap,mixed_cap))
        assert all(v<=b for row,cap in zip(counts.gram,gram,strict=True) for v,b in zip(row,cap,strict=True))
        worst = ProjectionCounts(n,counts.diagonal,25*(n-4*d),gram)
        assert folded_bounds(worst,37500)[2][1] < Fraction(3,32)
        print("connected 84-cell constructor",decorated,len(numbered),len(source),d,
              "uniform folded upper",float(folded_bounds(worst,37500)[2][1]),flush=True)


if __name__ == "__main__":
    matching_control()
    received_checks()
    two_joined_copies()
