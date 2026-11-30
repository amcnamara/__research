"""Select signed pivots on two full last-temperature prints, sample the word and score its original."""

from collections import Counter
from fractions import Fraction as F
from random import Random

import networkx as nx

from affine_basis_sampling_after_ferromagnetic_replica_bonds import ReplicaBonds, SoftRow
from check_replica_meter_words_on_both_complete_sat_printers import (
    PrintedMeter, observed_original, original_controls, path_program,
)
from normalized_sat_parities_from_replica_cluster_characters import ReplicaReader, TreeCluster
from ordinary_odds_reads_on_noisy_replica_sat_measurements import COPIES, LAST, odds_read, tilted_probability
from rounding_noisy_conditionals_on_cold_sat_row_bases import ERROR, coin_draw


def physical_trials(printing,targets,source_score,rng):
    frame = {v for v in printing.sites if rng.randrange(2)}
    def toggle(scope):
        return len(frame & scope)%2
    edges = []
    for pair in printing.pairs:
        signs,endpoints = [],[]
        for endpoint,scope in pair:
            pivot = printing.banks[scope][toggle(scope)][0]
            signs.append(printing.sign_of[pivot][1])
            endpoints.append(endpoint)
        edges.append((*endpoints,signs[0]^signs[1]))
    chart = ReplicaBonds(printing.regular,edges,LAST)
    clusters = []
    for group in nx.connected_components(chart.graph):
        simple = list(chart.graph.subgraph(group).edges(data=True))
        strengths = {data["copies"] for _,_,data in simple}
        assert len(strengths)<=1
        clusters.append(TreeCluster(group,[(u,v,data["sign"]) for u,v,data in simple],
                                    chart.penalty**next(iter(strengths),1)))
    exact = ReplicaReader(clusters)
    results = []
    for noise in range(4):
        for copies in (1,2):
            # Enumerate all possible iid flip patterns on the two finite old data addresses.
            base = []
            for i,(scope,target) in enumerate(zip(printing.data,targets)):
                sign = target^((noise>>i)&1)^toggle(scope)
                base.extend(printing.banks[scope][sign][:(copies if i==0 else 1)])
            def addresses(past,current=None,j=0):
                active = list(base)
                for idx,bit in enumerate(past):
                    scope = printing.wanted[idx]
                    active.extend(printing.banks[scope][bit^toggle(scope)][-COPIES:])
                if current is not None:
                    for sign in (0,1):
                        needed = 1 + (abs(j) if j and sign==(int(j>0)^toggle(current)) else 0)
                        bank = printing.banks[current][sign][-COPIES:]
                        active.extend(bank[:needed])
                assert len(set(active))==len(active)
                counts = Counter(printing.sign_of[pivot] for pivot in active)
                factors = []
                for scope in {s for s,_ in counts}:
                    net = counts[scope,0]-counts[scope,1]
                    if net:
                        factors.append(SoftRow(scope,int(net<0),abs(net)))
                return factors
            def mass(rows,scope):
                physical = exact.read([(row.scope,row.target,LAST**row.copies) for row in rows],scope)
                return 1-physical if toggle(scope) else physical
            for method in ("bonds","odds"):
                labels = []
                recorded = []
                for scope in printing.wanted:
                    baseline = addresses(labels)
                    true = mass(baseline,scope)
                    if method=="bonds":
                        program = chart.program(baseline)
                        word,tries = program.sample(chart.forest_bonds,rng,12000)
                        assert word is not None and program.missing_strength<=2
                        label = (sum(word[v] for v in scope)%2)^toggle(scope)
                        label ^= coin_draw(LAST**COPIES/(1+LAST**COPIES),rng)
                        recorded.append(tries)
                    else:
                        def reply(past,current,j):
                            actual = mass(addresses(past,current,j),current)
                            assert actual==tilted_probability(true,LAST**(-j))
                            return min(1,max(0,actual+rng.choice((-ERROR,ERROR))))
                        emitted,used,kind = odds_read(labels,scope,reply)
                        label = coin_draw(emitted,rng)
                        recorded.append((kind,len(used)))
                    labels.append(label)
                direct,completed = source_score(labels)
                results.append((method,noise,copies,direct,completed,recorded))
    return results


if __name__=="__main__":
    rng = Random(918725)
    source = original_controls(rng)
    for decorated in (False,True):
        data,target,meters,score,old_count,old_size = observed_original(
            source,decorated,rng,measure_original_scopes=True)
        chart = PrintedMeter(*path_program(data,meters),decorated,rng)
        trials = physical_trials(chart,target,score,rng)
        print("Expanded and original clauses, original cutoff",chart.size,old_size,F(3*old_count,32),flush=True)
        for method in ("bonds","odds"):
            cases = [row for row in trials if row[0]==method]
            details = [x for row in cases for x in row[-1]]
            print(method,"direct and filled native losses",[(row[3],row[4]) for row in cases],
                  "proposal counts or ordinary calls",details if method=="bonds" else dict(Counter(details)),
                  flush=True)
