"""A signed source only. Query some registered rows and score all shortened rows."""

from collections import Counter

import networkx as nx

from anchoring_public_capacity_across_many_switched_graphs import instance,recover
from check_both_verified_words_at_one_more_wrong_prism_chain import (
    checked_pair,dense_word,half,image,packet)
from check_interleaved_public_pivots_and_the_ternary_charge import direct_closure
from compressed_public_address_on_a_verified_sat_assignment import Field,Selector
from local_prime_equations_for_a_first_public_prism_pair import affine_step
from reading_projected_matching_chains_on_the_original_selector_rows import probe


def antecedents(rows):
    try:
        word,trials = direct_closure(rows)
    except ValueError as exc:
        if "empty" not in str(exc):
            raise
        print("both remaining unit closures fail")
    else:
        print("unit trials",trials,all(any(word.get(abs(i))==int(i>0) for i in c) for c in rows))
    for p in (2,3):
        view = affine_step(rows,p,integral=True)
        assert view is not None and view[1]
        print("affine prime, pins, residual",p,len(view[0]),len(view[1]))


def short_print(q,sign,bit):
    # The reduced shift is fixed by the test sign in advance. The producer
    # uses only its acquired bit to select the rank-one support.
    a,f,m,rows = q
    key = (3,3) if sign else (0,2)
    shift = image(rows,dense_word(m,a.encode(a.outer.words[key])))
    u = bit+2
    raw = a.encode(a.outer.words[u if u&1 else 0,u])
    s = image(rows,half(m,{i for i,b in enumerate(raw) if b}))
    ok,l,r,costs = checked_pair(m,f,rows,shift,s)
    assert ok and (l[0]^r[0])==sign and costs==[270336,306240+2*sign]


def run():
    tiny = packet()
    field = Field(1<<38)
    for sign in (0,1):
        g = nx.Graph(nx.paley_graph(13))
        # Both trials of the same public switch are checked by recover.
        rows,_ = instance(g,4,7,808+sign,[sign])
        antecedents(rows)
        status,answers,calls = recover(rows)
        print(status,calls)
        assert status=="verified" and len(answers)==3 and len(calls)==1
        mark = calls[0][0]
        word = answers[0]
        assert set(word)=={abs(i) for row in rows for i in row}
        assert all(any(word[abs(i)]==int(i>0) for i in row) for row in rows)
        official = Selector(word,rows,sign)
        probe(field,official)
        short_print(tiny,sign,word[mark])


if __name__=="__main__":
    run()
