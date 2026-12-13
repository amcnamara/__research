"""Move three destinations on a single cycle. Score both full one-repeat streams."""
from sys import argv

from check_named_words_under_one_switch_of_a_bipartite_prism_copy import score
from one_fixed_singleton_per_triangle_in_the_measured_prism import (
    switched, vacancy_probe, bitset)


def controls(inverted,enabled):
    h = switched(enabled)
    s = vacancy_probe(h,inverted)
    p = s.program
    j = p.prism()
    words = []
    for i,chosen in enumerate([set(),{1,4,7},{2,5,8}] if enabled else [set(),{4,7}]):
        word = s.lift(bitset(h.selection(chosen)))
        assert (word==p.default)==(i==0)
        y = p.ground(word,j.ground_factor-1 if i==2 else 0)
        u,v = j.probe
        b = ((y>>u)&1)^v
        assert b==int(enabled and i!=0)
        if b or i==0:
            words.append((b,y))
    assert p.m==162 and j.ground_factor==3**6<<1458 and len(j.checks)==5834
    return j,words


if __name__=="__main__":
    mode = bool(int(argv[1]))
    expected = [
        ("41fd63d18aa9adbb3801fa981c18f7ed63f78e7e640a86fdd7b26493205f162d",
         "f6ec8c61b164cfc468b4ab90ca76f2b3fc8723e6dd97d328eaef4167909ec0b6"),
        ("af4cb219dd7f040fcec42af13b34fc78af476e002bcc3d47ae3e612ebf227b69",
         "03fb509b358b991506bb9360253c34d722eebde4911ccfb79fd6805a179f3262"),
    ]
    assert score(mode,build=controls,replacements=360)==expected[int(mode)]
