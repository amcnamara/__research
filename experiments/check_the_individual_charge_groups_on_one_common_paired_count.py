"""One total, two prime tests and the same three recovered groups."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_the_conflicts_of_paired_demand_rows import Paired
from check_both_charges_after_every_conflict_pair_is_erased import restricted
from check_the_normalized_paired_rows_with_hidden_link_reversals import (
    connected_inputs, true_label)
from hidden_charge_groups_from_repeated_plane_records import recover,splits


def join_check(exe):
    rng = Random(55231)
    total = 0
    for bits in (0,9,66,159):
        # At zero bits all keys collide, including every false decomposition.
        values = [(rng.getrandbits(bits) << 4) ^ (i<<68) for i in range(82)]
        end = set(values[:12])
        pts = set(values[12:42])
        rem = set(values[42:])
        for a,b,c in zip(values[:12],values[12:24],values[24:36]):
            rem.add(a^b^c)
        def answer(joiner):
            return Counter((x,min(p,q),max(p,q))
                           for x,p,q in splits(end,rem,pts,joiner))
        oracle = answer(None)
        assert oracle and oracle==answer(exe)
        total += sum(oracle.values())
    print('small joins including total fingerprint collapse',total,flush=True)


def partial(source,result,forms,inverse,names):
    """The same seventeen effective site pins on every weaker test."""
    def choose(items,bit):
        return {i:s^result.flipped^(1-bit) for i,s in items}
    def score(values):
        y = [None]*source.nsites
        for part in result.parts:
            for name,s in part:
                i,_ = inverse[forms[name]]
                y[i-6] = int(values[name]==s)^result.flipped
        pos = source.assign(y)
        w = source.decorate(source.k,y,pos)
        assert all(true_label(source,w,names[i])==v for i,v in values.items())
        misses = source.score(source.k,y,pos)
        assert all(j<source.begin for j in misses)
        return [sum(y[i] for i in g) for g in source.sites],sorted(
            source.where[j] for j in misses)

    group = result.parts[1]
    pins = choose(group[:16],1) | choose(group[16:17],0)
    assert result.fill(pins,0) is None
    for moduli,target in [((),16),((3,),18),((5,),20)]:
        vals = result.fill(pins,0,moduli=moduli)
        assert pins.items()<=vals.items() and result.tests(vals,0)[1]
        counts,misses = score(vals)
        assert sorted(counts[1:])==[30-target,target]
        assert misses==[(g,q) for g in (1,2) for q in (3,5) if q not in moduli]
        print("seventeen",moduli,counts,"faults",misses,flush=True)
    subsets = [{i:v for i,v in pins.items() if i!=leave} for leave in pins]
    subsets += [choose(g[:16],v) for g in result.parts for v in (0,1)]
    for subset in subsets:
        vals = result.fill(subset,0)
        assert subset.items()<=vals.items() and result.extends(vals,0)
        assert not score(vals)[1] and result.fill(subset,1) is None
    print("pin deletions and uniform sixteen trials",len(subsets),"zero",flush=True)


def verify(kappa,exe,seed=772011):
    source = Paired(kappa,3,reverse=2)
    forms,marker,names,bits = restricted(connected_inputs(source),seed)
    inverse = {bits[i]^s:(i,s) for i in range(6,source.last) for s in (0,1)}
    if kappa:
        first = next(j for j,f in enumerate(forms) if f in inverse)
        other = forms.index(forms[first]^1)
        for a in (forms,names):
            a[first],a[other] = a[other],a[first]
        marker ^= 1

    stats = {}
    result = recover(forms,marker,joiner=exe,stats=stats)
    print('sign',kappa,'forms',len(forms),'complement',result.flipped,stats,flush=True)
    assert result.kappa==kappa and result.flipped==bool(kappa)
    assert stats['after']==[330,330,343]
    recovered = [frozenset(inverse[forms[name]][0]-6 for name,_ in g)
                 for g in result.parts]
    expected = list(map(frozenset,source.sites))
    assert recovered[0]==expected[0] and set(recovered)==set(expected)
    order = [expected.index(r) for r in recovered]
    for g in result.parts:
        for i,s in g:
            j,u = inverse[forms[i]]
            assert s==1^u^result.flipped^int(j in source.reversed_sites)
    print('group order',order,'first terms',[g[0] for g in result.parts],
          'record names',sum(names[i]>=2*source.n for g in result.parts for i,_ in g),
          flush=True)
    # On each report test the wrong marker also. Here the input marker
    # is complemented on the second print. Thus trial 0 is always honest.
    assert result.trials[0][0]==kappa and result.trials[1][0]!=kappa
    # Test all groups of counts independently of literal realization.
    reports = 0
    accepted = 0
    for counts in product(range(44),range(31),range(31)):
        targets = [counts[i] for i in order]
        values = {j:s^int(r>=c)^result.flipped
                  for g,c in zip(result.parts,targets,strict=True)
                  for r,(j,s) in enumerate(g)}
        for trial in (0,1):
            yes = (45<=sum(counts)<=58 and (counts[0]+kappa+(trial^kappa))%15==0
                   and counts[1]%15==counts[2]%15==0)
            assert result.extends(values,trial)==yes
            accepted += yes
            reports += 1
    print('count reports',reports,'extendible',accepted,flush=True)
    # For 1,3,5 the same total remains, all token clauses pass and at
    # least one prime rejects. A transfer of 15 restores actual extension.
    for delta in (0,1,3,5,15):
        desired = [15+13*kappa+delta,15-delta,15]
        y = [int(i<c) for sites,c in zip(source.sites,desired,strict=True)
             for i in range(len(sites))]
        pos = source.assign(y)
        w = source.decorate(kappa,y,pos)
        values = {i:true_label(source,w,names[i]) for g in result.parts for i,_ in g}
        counts,aggregate,residues = result.tests(values,0)
        assert aggregate and sum(counts)==45 and not result.extends(values,1)
        assert result.extends(values,0)==(delta%15==0)
        assert tuple(any(row) for row in residues)==(delta%3!=0,delta%5!=0)
        raw = sum(w[i] for i in range(6,source.last))
        assert raw==sum(y)==45+13*kappa
        faults = source.score(kappa,y,pos)
        assert all(i < source.begin for i in faults)
        broken = sorted(source.where[i] for i in faults)
        assert broken==[(i,q) for i in (0,1) for q in (3,5) if delta%q]
        print('moved',delta,'raw',raw,'signed',counts,'global',aggregate,'errors',
              broken,'of',len(source.rows),flush=True)
    partial(source,result,forms,inverse,names)


if __name__=='__main__':
    src = Path(__file__).with_name('join_two_binary_pairs_for_a_charge_partition.cpp')
    with TemporaryDirectory() as tmp:
        scanner = Path(tmp)/'join'
        run(['c++','-O3','-std=c++17','-Wall','-Wextra','-Werror',src,'-o',scanner],
            check=True)
        join_check(scanner)
        verify(0,scanner)
        verify(1,scanner)
