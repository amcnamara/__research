"""Use two common binary directions to answer an arbitrary number of literal clause queries."""

from collections import Counter
from fractions import Fraction


def aligned_reply(clauses, word, question):
    """Return one or three satisfying local assignments, preserving every single-site parity bit."""
    base = 0
    first = second = 0
    for j,r in enumerate(question):
        row = clauses[r]
        point = sum(word[abs(v)]<<i for i,v in enumerate(row))
        base |= point << (3*j)
        if not any(word[abs(v)] == (v>0) for v in row):
            first |= 1 << (3*j)
            second |= 2 << (3*j)
    if not first:
        return (base,)
    return tuple(sorted((base^first, base^second, base^first^second)))


def full_error_against_word(failed_fraction, copies):
    x = Fraction(failed_fraction,3)
    return 1-2*(1-x)**copies+(1-2*x)**copies


def shared_test_on_disjoint_failures(failed_fraction, copies, degree):
    """Exact full-address disagreement when active sites of failed rows have no other failure."""
    x = Fraction(failed_fraction,3)
    joint, alone = x/degree, x*(1-Fraction(1,degree))
    states = [(0,0,1-4*x+2*joint)]
    for color in (1,2):
        states.extend(((color,0,alone),(0,color,alone),(color,color,joint)))
    # Track seen colors in the two reports and whether their active site sets differ.
    distribution = {(0,0,False):Fraction(1)}
    for _ in range(copies):
        nxt=Counter()
        for (left,right,different),p in distribution.items():
            for a,b,w in states:
                nxt[left|a,right|b,different or a!=b]+=p*w
        distribution=nxt
    return sum(p for (a,b,different),p in distribution.items() if different and (a==3 or b==3))
