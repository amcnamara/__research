"""Compare optimal hidden-defect searches with full transcript laws and printed failures."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product

from check_sat_loss_at_five_row_junctions import literal_masks, print_native
from unique_defect_search_on_signed_cubic_graphs import charged_clauses, components, incident_rows, optimal_numerators
from zero_loss_moments_on_the_printed_five_row_source import lift_word, spin_maps


def graphs():
    k4 = tuple(combinations(range(4), 2))
    bipartite = tuple(product(range(3), range(3, 6)))
    prism = ((0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5))
    cube = tuple((x,x^(1<<j)) for x in range(8) for j in range(3) if not x >> j & 1)
    return ((4,k4), (6,bipartite), (6,prism), (8,cube))


def violations(word, rows, charges):
    return charges ^ sum(((word & sum(1<<j for j in row)).bit_count()%2) << v
                         for v, row in enumerate(rows))


def direct_numerators(words, defects, edge_count, vertices, budgets):
    ones = [sum(1<<k for k, word in enumerate(words) if word >> i & 1) for i in range(edge_count)]
    labelsets = [sum(1<<k for k, label in enumerate(defects) if label == v) for v in range(vertices)]
    assert len({x.bit_count() for x in labelsets}) == 1

    @cache
    def best(candidates, remaining):
        score = max((candidates & group).bit_count() for group in labelsets)
        total = candidates.bit_count()
        if not remaining or score == total:
            return score
        for yes_bits in ones:
            yes = candidates & yes_bits
            no = candidates ^ yes
            if yes and no:
                score = max(score, best(yes, remaining-1) + best(no, remaining-1))
                if score == total:
                    break
        return score

    full = (1 << len(words))-1
    return tuple(F(best(full, d)*vertices,len(words)) for d in budgets)


def graph_controls(stats):
    profiles = []
    for graph_name, (vertices, edges) in zip(("K4", "K3,3", "prism", "cube"), graphs()):
        rows = incident_rows(vertices, edges)
        all_edges = (1 << len(edges))-1
        charges = (1 << (vertices-1)) | 3
        words = range(1 << len(edges))
        defects = [violations(w,rows,charges) for w in words]
        variables = range(vertices)
        admissible = [w for w,v in enumerate(defects) if v.bit_count() == 1]
        targets = [defects[w].bit_length()-1 for w in admissible]
        assert set(defects) == {d for d in range(1<<vertices) if d.bit_count() % 2}
        stats["edge assignments and their odd violation sets"] += len(words)
        expansion = min(F(sum(((s>>u)^(s>>v)) & 1 for u,v in edges),s.bit_count())
                        for s in range(1,1<<vertices) if 2*s.bit_count() <= vertices)
        budgets = tuple(range(min(len(edges),6)+1))
        from_graph = optimal_numerators(vertices,edges,budgets)
        independent = direct_numerators(admissible,targets,len(edges),vertices,budgets)
        assert from_graph == independent
        profiles.append((graph_name,str(expansion),from_graph))
        edge_index = {tuple(sorted(e)): j for j,e in enumerate(edges)}
        cycles = [w for w in words if defects[w] == charges]
        first_at = [next(w for w in admissible if defects[w] == 1 << j) for j in variables]
        images = Counter()
        for permutation in permutations(variables):
            transformed = [tuple(sorted((permutation[a],permutation[b]))) for a,b in edges]
            if any(e not in edge_index for e in transformed):
                continue
            permuted_charge = sum(((charges >> j) & 1) << permutation[j] for j in variables)
            shift = next(w for w in words if defects[w] == permuted_charge)
            for j,w in enumerate(first_at):
                mapped = shift ^ sum(((w >> i) & 1) << edge_index[e] for i,e in enumerate(transformed))
                fiber = {mapped ^ cycle for cycle in cycles}
                assert fiber == {z for z in admissible if defects[z] == 1 << permutation[j]}
                images[j,permutation[j]] += 1
                stats["charge-corrected automorphisms covering the entire fixed-defect fiber"] += 1
        assert len(images) == vertices**2 and len(set(images.values())) == 1
        for d, value in zip(budgets,from_graph):
            if 2*d >= expansion*vertices:
                continue
            assert value <= 1 + F(d,1)/expansion
            for queried in combinations(range(len(edges)),d):
                free = all_edges ^ sum(1 << j for j in queried)
                parts = components(tuple(variables),edges,free)
                giant = max(parts,key=len)
                assert 2*len(giant)>vertices and vertices-len(giant) <= F(d,1)/expansion
                for j in queried:
                    prior = max(components(tuple(variables),edges,free | 1<<j),key=len)
                    assert set(giant)<=set(prior)
                stats["large nested residual components at charged query budgets"] += 1
            stats["optimal transcript scores against the expansion bound"] += 1
        stats["graph recurrences versus direct optimal decision trees"] += len(budgets)
        for vertex in range(vertices):
            matching = []
            used = {vertex}
            for i,(u,v) in enumerate(edges):
                if u not in used and v not in used:
                    matching.append(i)
                    used.update((u,v))
            true = next(w for w in admissible if defects[w]==1<<vertex)
            for r in range(len(matching)+1):
                changed = true ^ sum(1<<j for j in matching[:r])
                assert defects[changed].bit_count() == 1+2*r
                assert max(defects[w].bit_count() for w in words if (w^true).bit_count()<=r) == 1+2*r
                stats["exact local witness counts at a unique-defect input"] += 1
    return profiles


def native_controls(stats):
    columns = [(0,)*8,(1,)*8] + [tuple((x >> j & 1)^sign for x in range(8))
                                   for j,sign in product(range(3),range(2))]
    maximum = 0
    for a,b,c in product(columns,repeat=3):
        passed = 0
        for x in range(1,8):
            path = (0,a[x],b[x],c[x])
            passed += c[x] == 1 and all((x >> j & 1) or path[j] == path[j+1] for j in range(3))
        maximum = max(maximum,passed)
        stats["one-bit path projections for a single original clause"] += 1
    assert maximum == 6
    for vertices, edges in graphs()[:3]:
        rows = incident_rows(vertices,edges)
        charges = 1
        clauses = charged_clauses(rows,charges)
        words = range(1 << len(edges))
        defects = [violations(w,rows,charges) for w in words]
        corners = [Counter() for _ in rows]
        for word, bad in enumerate(defects):
            if bad.bit_count()==1:
                v = bad.bit_length()-1
                corners[v][sum(((word>>i)&1) << j for j,i in enumerate(rows[v]))] += 1
        protected = []
        reordered = []
        for v,row in enumerate(rows):
            patterns = [x for x in range(8) if x.bit_count()%2 != (charges >> v & 1)]
            keep = sorted(patterns,key=lambda x: -corners[v][x])[:2]
            protected.append(keep)
            sinks = sorted(set(patterns)-set(keep))
            for x,clause in zip(patterns,clauses[4*v:4*v+4]):
                target = next(y for y in sinks if y != x)
                delta = x ^ target
                middle = next(j for j in range(3) if not delta>>j & 1)
                wings = [j for j in range(3) if j != middle]
                reordered.append((clause[wings[0]],clause[middle],clause[wings[1]]))
        for source, custom in ((clauses,False),(reordered,True)):
            for decorated in (False,True):
                _, _, blocks = print_native(source,decorated)
                masks = [literal_masks(block) for block in blocks]
                for anchor in (0,1):
                    maps = spin_maps(source,decorated,anchor)
                    assert all(m.bit_count()<=1 for m,_ in maps)
                    single = 0
                    total = 0
                    for word,bad in enumerate(defects):
                        native = lift_word(source,word,decorated,anchor,True)
                        computed = sum((((word & m).bit_count()%2) ^ (sign<0)) << i
                                       for i,(m,sign) in enumerate(maps))
                        assert computed == native
                        failures = Counter()
                        for j,group in enumerate(masks):
                            failures[j//4] += sum(not (native & p) and native & n == n for p,n in group)
                        assert all(bool(failures[v]) == bool(bad>>v & 1) for v in range(vertices))
                        if not custom:
                            assert all(failures[v]==2*(bad>>v & 1) for v in range(vertices))
                        if bad.bit_count()==1:
                            total += 1
                            v = bad.bit_length()-1
                            corner = sum(((word>>i)&1) << j for j,i in enumerate(rows[v]))
                            if custom:
                                assert (sum(failures.values())==1) == (corner in protected[v])
                            single += sum(failures.values())==1
                        stats["literal rows at one-read physical coordinate sections"] += len(blocks)*len(blocks[0])
                    if custom:
                        assert 2*single >= total
                        stats["single-failure native words in the reordered hard distribution"] += single


def main():
    stats = Counter()
    profiles = graph_controls(stats)
    native_controls(stats)
    for name, count in stats.items():
        print(count, name)
    print("Optimal success numerators through six reads", profiles)


if __name__ == "__main__":
    main()
