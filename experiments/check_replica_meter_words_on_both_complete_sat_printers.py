"""Read entire printed replica programs and score the measured word on its original signed SAT print."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import count
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed, literal_score
from normalized_sat_parities_from_replica_cluster_characters import ReplicaReader, TreeCluster
from physical_replica_ports_on_the_bounded_occurrence_sat_meter import (
    balanced_bank, equality_stars, maximum_port_neighborhood, star,
)
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, ERROR, coin_draw, lower_interval_coin
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system


LAMBDA = 2*COLD/(1+COLD**2)


def hidden_print(source, decorated, rng):
    blocks = print_native(source,decorated)[2]
    return transformed([clause for block in blocks for clause in block],rng)


def observed_banks(raw):
    checks = SignedFourChecks(raw)
    target = odd_target(raw,checks.pivots)
    banks = defaultdict(lambda: ([],[]))
    for i,pivot in enumerate(checks.pivots):
        scope = frozenset(map(abs,checks.slots[pivot]))
        banks[scope][(target>>i)&1].append(pivot)
    return checks,banks


def neighborhood(decorated, full, rng):
    printed,_ = hidden_print(maximum_port_neighborhood(full),decorated,rng)
    raw,_,_ = recover_printed_junctions(printed)
    checks,banks = observed_banks(raw)
    counts = Counter(lit for pivot in checks.pivots for lit in checks.slots[pivot])
    assert max(counts.values())==64 and all(counts[lit]==counts[-lit] for lit in counts)
    assert Counter(sum(map(len,bank)) for bank in banks.values()) == ({48:1,2:80} if full else {48:1,1:160})
    assert all(tuple(map(len,bank))==(24,24) for bank in banks.values() if sum(map(len,bank))==48)
    if full:
        assert all(len(bank[0])==len(bank[1]) for bank in banks.values())
    return len(printed),len(checks.pivots)


def original_controls(rng):
    source = []
    pivots = count(100)
    planted = {j:rng.randrange(2) for j in range(1,63)}
    for tip in (60,61,62):
        for _ in range(3):
            ports = list(range(1,60))+[tip]
            rng.shuffle(ports)
            # At the planted word each literal pair contains one true and one false slot.
            signed = [v if planted[v]==j%2 else -v for j,v in enumerate(ports)]
            for orientation in (1,-1):
                source.extend(star(next(pivots),[orientation*v for v in signed]))
    return source


def observed_original(source,decorated,rng,*,measure_original_scopes=False):
    printed,_ = hidden_print(source,decorated,rng)
    raw,kind,mapping = recover_printed_junctions(printed)
    checks,banks = observed_banks(raw)
    scopes = sorted(banks,key=lambda s:tuple(sorted(s)))
    first,second = scopes[:2]
    common = sorted(first & second)
    missing, = set(checks.sites)-(first|second)
    special = common[0]
    reference = (set(common)-{special})|{missing}
    outside = [next(iter(first-second)),next(iter(second-first)),special]
    if measure_original_scopes:
        reference = set(common)
        outside[-1] = missing
    targets = [int(bool(banks[scope][1])) for scope in (first,second)]
    assert len(common)==len(reference)==59 and len(scopes)==3 and len(checks.sites)==62
    index = {v:i for i,v in enumerate(checks.sites)}
    equations = [((1<<index[abs(a)]) | (1<<index[abs(b)]),1^(a<0)^(b<0))
                 for _,a,b in checks.model.rows]
    coherent,_ = binary_system(equations,len(index))
    assert coherent is not None
    def checked(bits):
        loss,word = checks.round_word({v:1+2*bits.get(v,0) for v in checks.sites})
        native = _physical_word(printed,raw,kind,mapping,word,loss)
        assert loss==literal_score(printed,native)
        return loss
    def score(labels):
        plain = dict(zip(outside,labels,strict=True))
        fill = {v:1^((coherent>>index[v])&1) for v in reference}
        ref = sum(fill.values())%2
        fill.update({v:bit^ref for v,bit in plain.items()})
        assert all((sum(fill[j] for j in reference)+fill[v])%2==bit for v,bit in plain.items())
        direct,completed = checked(plain),checked(fill)
        assert completed<=30
        return direct,completed
    return (first,second),targets,[reference|{v} for v in outside],score,len(raw),len(printed)


def path_program(original, meters):
    sites = sorted(set.union(*(set(scope) for scope in meters)))
    names = count(1)
    ports = {v:{} for v in sites}
    for i,scope in enumerate(meters):
        for v in sorted(scope):
            ports[v][i] = next(names)
    loaded_site, = set(original[1])-set(original[0])
    extra = next(names)
    loaded, = ports[loaded_site].values()
    pivots = count(50000)
    rows = []
    for _ in range(40):
        private = [next(names) for _ in range(59)]
        rows.extend(equality_stars(loaded,extra,private,pivots,private_frame=True))
    for path in ports.values():
        group = list(path.values())
        for u,v in zip(group,group[1:]):
            dummies = [next(names) for _ in range(59)]
            rows.extend(equality_stars(u,v,dummies,pivots,private_frame=True))
    data = []
    for j,scope in enumerate(original):
        row = tuple(extra if v==loaded_site else list(ports[v].values())[0 if j==0 else -1]
                    for v in sorted(scope))
        data.append(row)
        rows.extend(balanced_bank(row,2,pivots))
    wanted = []
    for i,scope in enumerate(meters):
        row = tuple(ports[v][i] for v in sorted(scope))
        wanted.append(row)
        rows.extend(balanced_bank(row,24,pivots))
    return rows,data,wanted


class PrintedMeter:
    def __init__(self,source,data,wanted,decorated,rng):
        printed,names = hidden_print(source,decorated,rng)
        raw,_,_ = recover_printed_junctions(printed)
        checks,self.banks = observed_banks(raw)
        self.sign_of = {pivot:(scope,sign) for scope,banks in self.banks.items()
                        for sign,bank in enumerate(banks) for pivot in bank}
        self.sites = checks.sites
        self.data = [frozenset(abs(names[v]) for v in scope) for scope in data]
        self.wanted = [frozenset(abs(names[v]) for v in scope) for scope in wanted]
        self.size = len(printed)
        signed = Counter(v for p in checks.pivots for v in checks.slots[p])
        assert max(signed.values())==64 and all(signed[v]==signed[-v] for v in signed)
        regular = set().union(*self.data,*self.wanted)
        pairs = defaultdict(list)
        for scope,bank in self.banks.items():
            assert len(bank[0])==len(bank[1])
            if len(bank[0])==1:
                private = scope-regular
                endpoint, = scope & regular
                assert len(private)==59
                pairs[private].append((endpoint,scope))
        assert all(len(v)==2 for v in pairs.values())
        self.pairs = tuple(pairs.values())
        self.regular = regular
        assert len(self.pairs)==158 and len(regular)==181 and len(self.wanted)==3
        assert sum(len(a)+len(b) for a,b in self.banks.values())==784

    def read_word(self,targets,rng):
        frame = {v for v in self.sites if rng.randrange(2)}
        def toggle(scope):
            return len(frame & scope)%2
        graph = nx.Graph()
        graph.add_nodes_from(self.regular)
        equality_active = []
        for pair in self.pairs:
            endpoints,targets_on_edge = [],[]
            for endpoint,scope in pair:
                active = self.banks[scope][toggle(scope)][0]
                equality_active.append(active)
                parsed,sign = self.sign_of[active]
                assert parsed==scope
                endpoints.append(endpoint)
                targets_on_edge.append(sign)
            u,v = endpoints
            sign = targets_on_edge[0]^targets_on_edge[1]
            if graph.has_edge(u,v):
                assert graph[u][v]["sign"]==sign
                graph[u][v]["copies"] += 1
            else:
                graph.add_edge(u,v,sign=sign,copies=1)
        clusters = []
        for component in nx.connected_components(graph):
            edges = [(a,b,info["sign"]) for a,b,info in graph.subgraph(component).edges(data=True)]
            counts = {info["copies"] for _,_,info in graph.subgraph(component).edges(data=True)}
            assert len(counts)<=1
            clusters.append(TreeCluster(component,edges,LAMBDA**next(iter(counts),1)))
        reader = ReplicaReader(clusters)
        active = [self.banks[scope][target^toggle(scope)][0] for scope,target in zip(self.data,targets)]
        labels,values = [],[]
        tau = COLD**24/(1+COLD**24)
        for scope in self.wanted:
            neutral = [self.banks[scope][s][0] for s in (0,1)]
            counts = Counter(self.sign_of[p] for p in active+neutral)
            factors = []
            for mask in {m for m,_ in counts}:
                net = counts[mask,0]-counts[mask,1]
                if net:
                    factors.append((mask,int(net<0),COLD**abs(net)))
            physical = reader.read(factors,scope)
            p = 1-physical if toggle(scope) else physical
            report = min(1,max(0,p+rng.choice((-ERROR,ERROR))))
            chance = lower_interval_coin(tau+(1-2*tau)*report,(1-2*tau)*ERROR)
            bit = coin_draw(chance,rng)
            labels.append(bit)
            values.append(p)
            active.extend(self.banks[scope][bit^toggle(scope)])
        assert len(active)==74 and values[0]==values[2]==F(1,2) and values[1]!=F(1,2)
        path_spin = ((1-LAMBDA)/(1+LAMBDA))**59 * (1-LAMBDA**40)/(1+LAMBDA**40)
        bias = ((1-COLD)/(1+COLD))**2 * (1-COLD**24)/(1+COLD**24) * path_spin
        assert values[1] == (1-(-1)**(targets[0]^targets[1]^labels[0])*bias)/2
        occurrences = Counter(v for p in equality_active+active for v in self.sign_of[p][0])
        assert max(occurrences.values())==64
        return labels,values


if __name__=="__main__":
    rng = Random(193006)
    source = original_controls(rng)
    for decorated in (False,True):
        for full in (False,True):
            print("Saturated native neighborhood, decoration and full frame",decorated,full,
                  neighborhood(decorated,full,rng),flush=True)
        data,target,meters,score,old_count,old_size = observed_original(source,decorated,rng)
        chart = PrintedMeter(*path_program(data,meters),decorated,rng)
        results = []
        for _ in range(12):
            labels,p = chart.read_word(target,rng)
            results.append((*score(labels),round(float(p[1]),8)))
        cutoff = F(3*old_count,32)
        print("Complete expanded print, original print, original threshold and scores",
              chart.size,old_size,cutoff,results,flush=True)
