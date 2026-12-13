"""Form the shortened public Boolean border before either field verification."""

import numpy as np

from check_both_verified_words_at_one_more_wrong_prism_chain import (
    checked_pair, dense_word, half, image, packet)
from surviving_public_selector_monomials import models


def public(f,m,rows,shift):
    # A symmetric rank-one binary matrix has entries x, xy, y.
    # Each basis word defines a public column on the physical file.
    # Duplicate position patterns give identical polynomial equations.
    a = f.affine
    code = shift.copy()
    for base in ((1,0),(2,1),(0,2)):
        x = a.encode(a.outer.words[base])
        code = 2*code + image(rows,dense_word(m,x))
    eqs = [{term for i,term in enumerate((2,3,1,0)) if c>>i&1}
           for c in np.unique(code)]
    stats = {}
    found = models(2,eqs,2,4,stats)
    print("initial size, public roots",stats["base"],found)
    proposals = []
    for v in found:
        word = a.outer.words[v if v&1 else 0,v if v&2 else 0]
        dense = a.encode(word)
        assert np.array_equal(shift,image(rows,dense_word(m,dense)))
        proposals.append((sum(dense),v,dense))
    verified = []
    for _,v,dense in sorted(proposals):
        s = image(rows,half(m,{i for i,b in enumerate(dense) if b}))
        ok,l,r,costs = checked_pair(m,f,rows,shift,s)
        if ok:
            verified.append((v,l[0]^r[0],costs))
    return verified


if __name__=="__main__":
    affine,decoder,layout,triples = packet()
    for target in ((0,2),(3,3),(2,3)):
        # Only the driver knows the generating table.
        raw = affine.encode(affine.outer.words[target])
        sigma = image(triples,dense_word(layout,raw))
        answers = public(decoder,layout,triples,sigma)
        print(target,answers)
        if target==(2,3):
            assert not answers
        else:
            assert answers[0]==(target[1],target[1]%2,[270336,306240+2*(target[1]%2)])
