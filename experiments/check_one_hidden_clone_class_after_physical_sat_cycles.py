"""Read back a true signed socket lift, prove all physical one-site tests fail, and score the words."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from one_site_deletion_on_received_signed_sat_pairs import received_site_pair
from recovering_one_balancing_clone_class_from_numbered_sat_clauses import (
    first_balancing_cloud_pair, numbered_cloud_trials,
)
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from repeated_star_parities_in_the_signed_socket_lift import recover
from supported_signed_triangles_in_both_folded_sat_banks import switched_triangle_source


def socket_input():
    fixture=switched_triangle_source(117,one_clique=True,copies=1,trap_rounds=2,
                                    bank_choices=(0,0,0,1,1,1))
    base=tuple(tuple(v for _,a,b in fixture.rows[i:i+30] for v in (a,b))
               for i in range(0,len(fixture.rows),30))
    lift=SocketLift(base,32,64,Random(15219),by_sign=True)
    return tuple(ordinary_rows(tuple(lift.materialize()))),lift


def contradiction_triangles(rows,stats):
    signed={}
    neighbors=defaultdict(set)
    quota=Counter()
    for _,a,b in rows:
        quota[a]+=1
        quota[b]+=1
        u,v=sorted((abs(a),abs(b)))
        q=int((a>0)==(b>0))
        assert signed.setdefault((u,v),q)==q
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert len(neighbors)==960 and all(quota[v]==quota[-v]==32 for v in neighbors)
    triangles=[]
    for (a,b),q in sorted(signed.items()):
        for c in sorted(neighbors[a] & neighbors[b]):
            if c>b and q ^ signed[a,c] ^ signed[b,c]:
                triangles.append((a,b,c))
    assert len(triangles)==124
    used,packing=set(),[]
    for triangle in triangles:
        if not used.intersection(triangle):
            packing.append(triangle)
            used.update(triangle)
    assert len(packing)==4 and len(used)==12
    for v in neighbors:
        witness=next(tri for tri in packing if v not in tri)
        assert sum(signed[a,b] for a,b in combinations(witness,2))%2==1
        stats["physical single-site deletions refuted"]+=1
    # Four disjoint contradictions already force all sites of a minimum set
    # into the triangle support. Test all four-site choices on that support.
    support=sorted({v for tri in triangles for v in tri})
    assert len(support)==16
    covers=[]
    for sites in combinations(support,4):
        stats["physical four-site choices"]+=1
        removed=set(sites)
        if all(removed.intersection(tri) for tri in triangles):
            covers.append(sites)
    assert len(covers)==2
    for removed in covers:
        values={}
        for root in neighbors:
            if root in removed or root in values:
                continue
            values[root]=0
            todo=[root]
            while todo:
                a=todo.pop()
                for b in neighbors[a]:
                    if b in removed:
                        continue
                    bit=values[a]^signed[tuple(sorted((a,b)))]
                    if b in values:
                        assert values[b]==bit
                    else:
                        values[b]=bit
                        todo.append(b)
    stats["signed frustrated triangles"]+=len(triangles)
    return tuple(packing),tuple(covers)


def difference_rank(masks,length):
    basis={}
    for i,v in enumerate(masks):
        v^=masks[i-i%length]
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v^=basis[k]
    return len(basis)


def check_socket_and_divisors(source,lift,stats):
    rows=source.rows
    pivot_ids=[star.pivot for star in source.stars]
    blocks=[rows[i:i+30] for i in range(0,len(rows),30)]
    sites=[{abs(v) for _,a,b in star for v in (a,b)} for star in blocks]
    assert len(blocks)==1024 and all(len(s)==60 for s in sites)
    # Directly witness a four-cycle of the pivot-to-site incidence graph.
    # The finite socket test is not an assertion of registered large girth.
    assert len(sites[0] & sites[1])>=2
    adj=defaultdict(set)
    for p,s in zip(pivot_ids,sites,strict=True):
        adj[p]=s
        for v in s:
            adj[v].add(p)
    reached=set()
    todo=[pivot_ids[0]]
    while todo:
        v=todo.pop()
        if v not in reached:
            reached.add(v)
            todo.extend(adj[v]-reached)
    assert len(reached)==1984
    masks=[sum(1<<(v-1) for v in s) for s in sites]
    ranks=(0,332,460,460,460,460,460,468,470,470,470)
    accepted=[]
    for k,expect in enumerate(ranks):
        length=1<<k
        assert difference_rank(masks,length)==expect
        stats["replication ranks"]+=1
        try:
            q=recover(rows,[pivot_ids[i:i+length] for i in range(0,len(pivot_ids),length)],
                      designated_pivots=pivot_ids)
        except ValueError as err:
            if length==64:
                assert "no coherent quotient" in str(err)
            continue
        accepted.append(length)
        if length>1:
            groups=[{q.coordinates[v] for v in cloud} for cloud in lift.clouds.values()]
            assert all(len(g)==1 for g in groups)
            assert len({next(iter(g))[0] for g in groups})==len(groups)==500
            stats["oracle-side cloud comparisons"]+=len(groups)
    assert accepted==[1,4,8,16,32]


def check_trial(trial,printed,raw,packing,covers,stats):
    if not trial.words:
        assert trial.length==1 and trial.type_count==960
        return
    assert trial.type_count==500 and trial.removed_type==214
    removed=set(trial.removed_sites)
    assert trial.removed_sites in covers
    assert len(removed)==4 and all(len(removed.intersection(tri))==1 for tri in packing)
    first,second=trial.words
    for p,a,b in raw:
        assert first[abs(p)]==second[abs(p)]
        assert first[abs(a)]!=second[abs(a)] and first[abs(b)]!=second[abs(b)]
        if abs(a) not in removed and abs(b) not in removed:
            assert (first[abs(a)]^(a<0))!=(first[abs(b)]^(b<0))
        stats["projected raw pair checks"]+=1
    check_full(printed,raw,trial.words,(0,0),stats)


def main():
    generated,lift=socket_input()
    assert Counter(map(len,lift.clouds.values()))=={1:348,4:151,8:1}
    stats=Counter()
    for decorated in (False,True):
        printed=print_permuted(generated,decorated,745)
        source,mode=record_from_native(printed)
        assert mode==decorated and source.rows==generated
        packing,covers=contradiction_triangles(source.rows,stats)
        check_socket_and_divisors(source,lift,stats)
        direct=received_site_pair(printed)
        assert direct.words==() and direct.deletion.exterior is None
        entries=[]
        for trial in numbered_cloud_trials(printed):
            entries.append((trial.length,len(trial.words)))
            check_trial(trial,printed,source.rows,packing,covers,stats)
        assert entries==[(1,0),(4,2),(8,2),(16,2),(32,2)]
        del trial
        first=first_balancing_cloud_pair(printed)
        assert first.length==4
        check_trial(first,printed,source.rows,packing,covers,stats)
        print("numbered socket",decorated,len(printed),packing,first.removed_sites,entries,flush=True)
    print(dict(stats),flush=True)


if __name__=="__main__":
    main()
