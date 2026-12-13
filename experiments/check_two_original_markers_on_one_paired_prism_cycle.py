"""Two paired-cycle tests on both one-repeat native files. Larger weights are grouped."""
from sys import argv

from check_named_words_under_one_switch_of_a_bipartite_prism_copy import score
from one_cycle_of_paired_contacts_with_buffered_prism_flags import (
    CycleContacts, bitset, probe, toy, transposition)


def samples(size,invert,enabled):
    h = transposition(4) if size==9 else toy().contacts
    active = [{0,7},{0,3,5,7}] if size==9 else [{0,10},{0,11}]
    if not enabled:
        h = CycleContacts.shift(size)
        active = []
    s = probe(h,invert)
    p = s.program
    j = p.prism()
    out = []
    for i,chosen in enumerate([set()]+active):
        word = s.lift(bitset(h.selection(chosen)))
        assert (word==p.default)==(i==0)
        w = p.ground(word,j.ground_factor-1 if i==2 else 0)
        a,b = j.probe
        mark = ((w>>a)&1)^b
        assert mark==(i!=0)
        out.append((mark,w))
    return j,out


if __name__=="__main__":
    n,sign = map(int,argv[1:])
    assert n in (9,21) and sign in (0,1)
    expected = {
        (9,0): ("41fd63d18aa9adbb3801fa981c18f7ed63f78e7e640a86fdd7b26493205f162d",
                "20131b533c33be5e918a53f3879cfe54b2459614187027ed61982b7346e49c2c"),
        (9,1): ("af4cb219dd7f040fcec42af13b34fc78af476e002bcc3d47ae3e612ebf227b69",
                "5a144d3b4674d4850d0bc6ad2d9e679607781655513947a5635c1c0f6f40416c"),
        (21,0): ("d8571c08e22c735efbffc7ab7ef369bd6f4e8096e524524a4dc34ef57c2e34b0",
                 "21ed1d73c9077467135239eb83a8ea99641ffadc2cc043cbd6fcc8e34bb3a666"),
        (21,1): ("6fd1cbc60ec6bec92c380770658e15a7e05c6f59e6419cb39e524a3e7591a921",
                 "803f26528c0c7831550a0b9cbed836aa02145c0478a031811c910cc340ef0f4f"),
    }
    assert score(bool(sign),build=lambda i,e:samples(n,i,e),
                 replacements=240 if n==9 else 1800)==expected[n,sign]
