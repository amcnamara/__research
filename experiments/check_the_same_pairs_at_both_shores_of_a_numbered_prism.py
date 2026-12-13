"""One measured default and two marked lifts at both tap signs on the 60-cell homogeneous host."""
from sys import argv

from a_three_way_copy_in_simple_bipartite_prism_exchanges import bitset
from check_named_words_under_one_switch_of_a_bipartite_prism_copy import score
from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import compact


def controls(inverted,enabled):
    host = compact(enabled)
    splitter = host.program(0,inverted)
    p = splitter.program
    job = p.prism()
    assert p.m==540 and job.ground_factor==3**6<<4860
    assert host.radix==12**3 and len(job.checks)==19442
    result = []
    for i in range(3 if enabled else 1):
        chosen = host.selection({i},[0,host.radix//2,host.radix-1][i])
        word = splitter.lift(bitset(chosen))
        assert (word==p.default)==(i==0)
        y = p.ground(word,job.ground_factor-1 if i==2 else 0)
        u,b = job.probe
        flag = ((y>>u)&1)^b
        assert flag==int(i!=0)
        result.append((flag,y))
    return job,result


if __name__=="__main__":
    decorated = bool(int(argv[1]))
    expected = [
        ("675a675bf379e9a574fed83345e69f278731985d7837580f904fc452529ede67",
         "0aa1488e48358aced258ade2cb831bc49c784d9b7184b41685031f3197cc9c57"),
        ("26b06650d2c8f0d34fd24fa167c1d5d1c7c2ab5fdd0d40c5eb47e3976dc0d68b",
         "f43bd92cf69bb97cb65d10faa888c2fbad72d513117fa2ce25ae37e67c624a0e"),
    ]
    assert score(decorated,build=controls,replacements=480)==expected[int(decorated)]
