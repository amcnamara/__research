"""Read the two probe signs on a single transposition of two singleton targets."""
from sys import argv

from check_named_words_under_one_switch_of_a_bipartite_prism_copy import score
from permuted_singletons_on_cycles_of_paired_prism_contacts import compact,bitset


def controls(inverted,enabled):
    h = compact(enabled)
    s = h.program(inverted)
    p = s.program
    j = p.prism()
    result = []
    for i,chosen in enumerate([set(),{2,3},{2,4}] if enabled else [set()]):
        labels = h.selection(chosen)
        word = s.lift(bitset(labels))
        assert (word==p.default)==(i==0)
        y = p.ground(word,j.ground_factor-1 if i==2 else 0)
        u,b = j.probe
        flag = ((y>>u)&1)^b
        assert flag==int(i!=0)
        result.append((flag,y))
    assert p.m==162 and j.ground_factor==3**6<<1458 and len(j.checks)==5834
    return j,result


if __name__=="__main__":
    mode = bool(int(argv[1]))
    expected = [
        ("41fd63d18aa9adbb3801fa981c18f7ed63f78e7e640a86fdd7b26493205f162d",
         "7aa8cf53892622807af5cbaf5e87bbd767a0781e06418594d311c87501448d12"),
        ("af4cb219dd7f040fcec42af13b34fc78af476e002bcc3d47ae3e612ebf227b69",
         "bca615b4393bf177d4a6454e6cf32316c5411f100074d97fd847154ce9376267"),
    ]
    assert score(mode,build=controls,replacements=240)==expected[int(mode)]
