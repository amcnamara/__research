"""Check all small two-bit trace distances, a nonplanar mixed sum and literal reconstruction."""

from itertools import combinations,product
from random import Random

from check_rank_perturbations_across_disjoint_balanced_tables import spaces
from check_regular_matroids_in_one_balanced_clone_table import cycle_print
from cographic_local_normals import valid_flows
from decoding_a_signed_graph_hub_with_many_triangle_ports import EVEN,Leaf,decode_hub,trace_prices
from graphic_row_syndromes_on_signed_pivot_clauses import word_with_parities
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,odd_target
from signed_population_classes_on_robust_row_inputs import loss
from singer_sat_interfaces import echelon


def all_trace_prices():
    checked = positive = 0
    for n in range(4):
        for code in spaces(2+n):
            fibers = {t:[x>>2 for x in code if x & 3==t] for t in range(4)}
            if any(not y for y in fibers.values()):
                continue
            for received in range(1 << n):
                table = {t | ((t.bit_count()%2) << 2):min((x^received).bit_count() for x in ys)
                         for t,ys in fibers.items()}
                base,terms = trace_prices(3,table)
                assert all(2*y<=sum(table.values()) for y in table.values())
                for t,y in table.items():
                    actual = base+sum(w for j,(b,w) in enumerate(terms) if (t>>j & 1)!=b)
                    assert actual==4*y
                    checked += 1
                positive += base>0
    try:
        trace_prices(3,{0:0,3:0,5:0,6:1})
    except ValueError:
        pass
    else:
        raise AssertionError("one forbidden trace cannot be a linear-code Hamming table")
    return checked,positive


BOND = tuple(product(range(3),range(3,6)))
CYCLES = valid_flows(6,BOND)
FIBERS = {t:[y>>3 for y in CYCLES if y & 7==t] for t in EVEN}


def mixed_layout(k):
    hub = []
    ports = []
    for j in range(k):
        clique = list(range(5*j,5*j+5))
        port = tuple(combinations(clique[:3],2))
        ports.append(port)
        hub.extend(e for e in combinations(clique,2) if e not in port)
        if k>=3:
            hub.extend((u,(u+5)%(5*k)) for u in clique)
    return hub,ports


def cut_values(edges,mask):
    return sum((((mask >> u)^(mask >> v)) & 1) << j for j,(u,v) in enumerate(edges))


def generators(hub,ports):
    words = []
    for v in range(1+max(u for edge in hub for u in edge)):
        z = 1 << v
        y = cut_values(hub,z)
        for j,port in enumerate(ports):
            y |= min(FIBERS[cut_values(port,z)]) << (len(hub)+6*j)
        words.append(y)
    for j in range(len(ports)):
        words.extend(z << (len(hub)+6*j) for z in echelon(FIBERS[0]).values())
    # The chosen minimum representatives need not be linear in the boundary.
    # Their discrepancy from any linear section is an available zero-trace cycle.
    return words


def all_mixed_targets():
    hub,ports = mixed_layout(1)
    port = ports[0]
    code = {cut_values(hub,z) | (y << len(hub)) for z in range(32) for y in FIBERS[cut_values(port,z)]}
    weights = {}
    negative_preferences = 0
    for received in range(64):
        table = Leaf(port,BOND,tuple(received>>i & 1 for i in range(6))).choices()
        f = {t:val for t,(val,y) in table.items()}
        base,terms = trace_prices(3,f)
        weights[received] = base,terms
        negative_preferences += any(b and w for b,w in terms)
        assert all(val==min((y^received).bit_count() for y in FIBERS[t]) for t,val in f.items())
    evaluations = [(cut_values(hub,z),cut_values(port,z)) for z in range(16)]
    for target in range(1 << 13):
        top = target & 127
        base,terms = weights[target >> 7]
        best4 = min(4*(r^top).bit_count()+base+sum(w for j,(b,w) in enumerate(terms) if (t>>j & 1)!=b)
                    for r,t in evaluations)
        assert best4==4*min((x^target).bit_count() for x in code)
    return len(code),1<<13,negative_preferences


def split_targets(hub,ports,word):
    owned = [(e,word>>j & 1) for j,e in enumerate(hub)]
    leaves = [Leaf(p,BOND,tuple(word>>(len(hub)+6*i+j)&1 for j in range(6))) for i,p in enumerate(ports)]
    return owned,leaves


def larger_hubs():
    results = []
    rng = Random(137)
    for k in (3,17,257):
        hub,ports = mixed_layout(k)
        truth = rng.getrandbits(5*k)
        old = cut_values(hub,truth)
        for j,port in enumerate(ports):
            old |= rng.choice(FIBERS[cut_values(port,truth)]) << (len(hub)+6*j)
        size = len(hub)+6*k
        target = old^(1 << (size-1))
        owned,leaves = split_targets(hub,ports,target)
        value,word = decode_hub(owned,leaves)
        assert value==sum(bit!=(target>>i&1) for i,bit in enumerate(word))<3*size/32
        results.append((k,size,value))
    return results


def literal_lift():
    hub,ports = mixed_layout(1)
    gen = generators(hub,ports)
    m = len(hub)+6
    columns = [sum(((x>>j)&1) << i for i,x in enumerate(gen)) for j in range(m)]
    assert all(x and x.bit_count()<=30 for x in columns) and max(x.bit_count() for x in gen)<=30
    rows,cycles,_ = cycle_print(columns,36,7,732)
    rng = Random(882)
    truth = 0
    for r in gen:
        if rng.randrange(2):
            truth ^= r
    logical = truth^1
    for j,cycle in enumerate(cycles):
        if logical >> j & 1:
            e = cycle[0]
            row = list(rows[e])
            i = next(i for i,v in enumerate(row) if v>0)
            row[i] = -row[i]
            rows[e] = tuple(row)
    names = sorted({abs(v) for r in rows for v in r})
    gauge = {v:rng.choice((-1,1)) for v in names}
    rows = [tuple(v*gauge[abs(v)] for v in r) for r in rows]
    h = [odd_target(r) for r in rows]
    target = sum((sum(h[e] for e in cyc)%2)<<j for j,cyc in enumerate(cycles))
    owned,leaves = split_targets(hub,ports,target)
    errors,word = decode_hub(owned,leaves,normalizer=len(rows))
    y = h.copy()
    for j,(want,cycle) in enumerate(zip(word,cycles)):
        if (target >> j & 1)!=want:
            y[cycle[0]] ^= 1
    names,masks,_,_ = form_basis(rows)
    old = word_with_parities(names,masks,y)
    actual = [sum(old[abs(v)] for v in r)%2 for r in rows]
    assert actual==y and errors==sum(a!=b for a,b in zip(actual,h))
    value = loss(rows,old)
    assert value<=errors<3*len(rows)/32
    return len(rows),len(names),errors,value


if __name__=="__main__":
    print("all exact trace prices and positive offsets",all_trace_prices())
    print("mixed words, all exact received distances, shifted leaf prices",all_mixed_targets())
    print("high-degree triangle hubs and recovered errors",larger_hubs())
    print("literal mixed-word rows, sites, parities and failures",literal_lift())
