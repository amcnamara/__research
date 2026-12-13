"""Look up the sign using one labelled interior connection per input."""

from collections import Counter
from check_high_order_marker_marginals_on_linear_prism_colors import connect, piece as left
from check_one_numbered_prism_link_for_a_hidden_parity_sign import OneRead
from nonzero_multiplicity_on_the_hidden_matching_boundary import piece


def sites(m, bits):
    left_rows = 54*(2*m+3)
    right_inputs = 2*(9*m+bits)
    length = 162*(11*m+bits+3)
    edge = 3*left_rows+27*(5*m+2)
    q = length+edge
    link = 2+27*length+3*q
    third = left_rows+18*right_inputs+9*(5*m-1)
    return length, edge, q, link, third


def direct(m, bits, *, edges=None, successor=None, links=None):
    length, edge, q, link, base = sites(m, bits)
    if edges is not None:
        tag = edges[edge][2]
    else:
        if successor is not None:
            color = successor[q]
        else:
            u, _, _ = links[link]
            ladder = 4*((3+27*length+5)//6)
            color, extra = divmod((u-ladder)//12-4, 6)
            assert extra==0
        tag = (color-2*length)//3
    assert tag in (base, base+18)
    return int(tag!=base)


def pair(m, bits, links, trit, coin):
    sign = direct(m, bits, links=links)
    return coin, coin ^ int(not sign and trit!=0)


def compare(m, bits, support, physical):
    length, edge, q, link, base = sites(m, bits)
    a, h = left(m, None)
    records = []
    for sign in (0,1):
        b, ports = piece(m,support,sign,bits)
        assert h==ports
        edges, split = connect(a,b,h)
        program = split.program
        assert len(edges)==program.m==length and program.successor[edge]==q
        assert edges[edge]==(edge//3, edge//3, base+18*sign)
        for arg, data, address in (("edges",edges,edge),("successor",program.successor,q)):
            view = OneRead(data)
            assert direct(m,bits,**{arg:view})==sign and view.read==[address]
        if physical:
            job = program.prism()
            assert len(job.checks)==2+36*length
            view = OneRead(job.checks)
            assert direct(m,bits,links=view)==sign and view.read==[link]
            choices = Counter(pair(m,bits,OneRead(job.checks),trit,coin)
                              for coin in (0,1) for trit in range(3))
            assert choices==({(0,0):3,(1,1):3} if sign else
                             {(0,0):1,(1,1):1,(0,1):2,(1,0):2})
            print("Input m bits support sign, sites, checks, link, pair",
                  m,bits,support,sign,(length,edge,q,link),len(job.checks),
                  job.checks[link],choices,flush=True)
            records.append((*job.checks[link],job.probe))
            del job
    if physical:
        first, second = records
        assert first[0]!=second[0] and first[1:]==second[1:]


if __name__=="__main__":
    for m,bits,support in ((2,2,3),(3,3,5),(3,0,6)):
        compare(m,bits,support,True)
    compare(5,8,19,False)
    print("All three access paths recovered the same sign.",flush=True)
