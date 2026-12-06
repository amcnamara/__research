"""Price the three published matching calls on the same concealed signed prism as its SAT reader."""

import argparse
import json
from pathlib import Path
from random import Random
from unittest.mock import patch

import complete_folded_prices_from_three_bipartite_horn_matchings as policy
from check_matching_and_shared_characters_on_the_hidden_prism import physical_comparison
from check_named_one_seed_horn_certificates import record_signed_word
from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from marked_cographic_syndromes_on_antipodal_horn_regions import priced_nomination_word
from nonlinear_two_mode_gates_on_signed_clause_nominations import mandatory_requests
from one_positive_seed_in_the_signed_sat_ring import split_work
from pair_projections_of_matchings_on_signed_horn_requests import matching_queries
from recovering_the_old_formula_from_signed_prism_conflicts import prism_center_word
from signed_nomination_conflicts_on_a_circular_ladder import occurrence_formula, prism_requests
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def source_rows(holes):
    return tuple(literal_row(tuple(3*j+i for i in (1,2,3)), h)
                 for j, group in enumerate(holes) for h in sorted(group))


def work_from_rows(rows):
    cloned,_ = occurrence_formula(rows)
    host = prism_requests(cloned,separate_boundaries=True)
    tables,_ = mandatory_requests(host.requests)
    return host,table_rows(tables)


def observe_colors(call):
    """Record the unchanged reader's geometric edges, including each residual graph."""
    menu = []
    numbered = []
    def observe(graph):
        endpoints = {e:tuple(sorted((a,b))) for a,b,e in graph.edges.data("name")}
        numbered.append(tuple(sorted((a,b,e) for e,(a,b) in endpoints.items())))
        solve = matching_queries(graph)
        def matched(pins):
            selected = solve(pins)
            menu.append(frozenset(endpoints[e] for e in selected))
            return selected
        return matched
    with patch.object(policy,"matching_queries",observe):
        result = call()
    assert len(menu)==3 and len(numbered)==3
    return result,tuple(menu),tuple(numbered)


def measured_work(rows):
    host,work = work_from_rows(rows)
    record = {}
    def run():
        return priced_nomination_word(signed_tables(work),work,
                                      lambda p:policy.cheapest_matching_color(p,record))
    _,menu,numbered = observe_colors(run)
    assert set.union(*(set(part) for part in menu))==set(host.names)
    return host,menu,numbered,record["costs"]


def forecasts(host,menu,groups):
    inverse = {v:edge for edge,v in host.names.items()}
    blocks = [tuple(inverse[host.rail(host.variables[15*j+5*r+1])] for r in range(3))
              for j in range(groups)]
    return [tuple(sum((p in edges)<<i for i,p in enumerate(triple)) for triple in blocks)
            for edges in menu]


def choose_holes(guesses):
    """Return five forbidden old corners per group, with a simultaneous hit certificate."""
    hits = [0]*len(guesses)
    potentials = [1]*len(guesses)
    holes = []
    for column in zip(*guesses,strict=True):
        weights = [0]*8
        for mass,c in zip(potentials,column,strict=True):
            weights[c] += mass
        chosen = frozenset(sorted(range(8),key=lambda c:(-weights[c],c))[:5])
        holes.append(chosen)
        hits = [h+int(c in chosen) for h,c in zip(hits,column,strict=True)]
        potentials = [mass*(99 if c in chosen else 100) for mass,c in zip(potentials,column,strict=True)]
    k = len(holes)
    assert all(99**h*160**k<=len(hits)*159**k*100**h for h in hits)
    if len(hits)<=5:
        assert min(hits)==k
    return holes,hits


def dihedral_menu(host,menu):
    n = len(host.graph)//2
    for swap in (0,1):
        for step in (1,-1):
            for start in range(n):
                def move(x):
                    return (start+step*(x%n))%n+(x//n ^ swap)*n
                for matching in menu:
                    yield frozenset(tuple(sorted((move(a),move(b)))) for a,b in matching)


def measured_cost(host,matching):
    names = {host.names[e] for e in matching}
    return sum(a in names and b in names for a,b in host.conflicts.values())


def adversarial_source(k):
    host,menu,numbered,_ = measured_work(source_rows([{0,1,2,3,4}]*k))
    holes,hits = choose_holes(forecasts(host,menu,k))
    rows = source_rows(holes)
    other,new_menu,new_numbered,costs = measured_work(rows)
    assert menu==new_menu and numbered==new_numbered
    assert list(costs)==[measured_cost(other,part) for part in menu]
    assert all(c>=h for c,h in zip(costs,hits,strict=True))
    return rows,new_menu,new_numbered,costs


def ordered_nominee_disguise(raw,seed):
    """Keep only the order of z sites and conceal signed names, row order and literal order."""
    rng = Random(seed)
    size = 1+max(abs(v) for r in raw for v in r)
    other = [v for v in range(1,size) if v%4!=3]
    shuffled = other.copy()
    rng.shuffle(shuffled)
    names = list(range(size))
    for v,w in zip(other,shuffled,strict=True):
        names[v] = w
    for v in range(1,size):
        if rng.getrandbits(1):
            names[v] = -names[v]
    rows = []
    for r in raw:
        values = [names[abs(lit)] if lit>0 else -names[-lit] for lit in r]
        rng.shuffle(values)
        rows.append(tuple(values))
    rng.shuffle(rows)
    return rows


def complete_words():
    rows,menu,numbered,costs = adversarial_source(1)
    _,work = work_from_rows(rows)
    raw = ordered_nominee_disguise(encode(split_work(work)).rows,52516271)
    print("Old signing and forecast costs",rows,costs,flush=True)
    records = {}
    outputs = {}
    for role,solver in (("color",policy.cheapest_matching_color),("prism",prism_center_word)):
        info = {}
        def read():
            return policy.received_matching_labels(raw,solver,record=info)
        if role=="color":
            output,observed,actual = observe_colors(read)
            assert actual==numbered and observed==menu and info["costs"]==costs
        else:
            output = read()
        word,_ = output
        d = loss(raw,word)
        assert d==(min(costs) if role=="color" else 0)
        assert info["profile"]==(993000-d,0,d) and len(raw)==1655000
        outputs[role] = output
        records[role] = record_signed_word(raw,word,d)
        print("Complete signed raw word",role,d,flush=True)
    site,native = physical_comparison(raw,outputs)
    print("Supported native records",site,
          {k:[f["unsatisfied"] for f in r.values()] for k,r in native.items()},flush=True)
    return {"old":rows,"raw":records,"native":native,"site":site}


def geometry_tests():
    answers = []
    for k in (1,2,5,8):
        rows,_,_,costs = adversarial_source(k)
        answers.append((k,len(rows),costs))
    # Test every geometric frame of all three candidates on the very same five-clause signing.
    seed,menu,_,_ = measured_work(source_rows([{0,1,2,3,4}]*2))
    guesses = forecasts(seed,dihedral_menu(seed,menu),2)
    holes,hits = choose_holes(guesses)
    host,_ = work_from_rows(source_rows(holes))
    assert all(measured_cost(host,p)>=h for p,h in zip(dihedral_menu(seed,menu),hits,strict=True))
    first,p0,n0,c0 = measured_work(source_rows([{0,1,2,4,7}]))
    second,p1,n1,c1 = measured_work(source_rows([{0,3,5,6,7}]))
    assert n0==n1 and p0==p1
    changed = set(first.conflicts.values())^set(second.conflicts.values())
    assert changed and c0!=c1
    print("Changed signed pairs at fixed numbered graph",len(changed),c0,c1,flush=True)
    _,uniform = choose_holes([[c]*80 for c in range(8)])
    assert uniform==[50]*8
    return answers,(len(guesses),min(hits),max(hits)),uniform


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words",action="store_true")
    parser.add_argument("--write-words",action="store_true")
    args = parser.parse_args()
    if args.words or args.write_words:
        archive = json.dumps(complete_words(),indent=2)+"\n"
        path = Path(__file__).with_name("three_actual_matching_colors_on_the_same_prism.json")
        if args.write_words:
            path.write_text(archive)
        else:
            assert archive==path.read_text()
    else:
        print("Numbered graph, forecasts and actual menu",geometry_tests(),flush=True)
