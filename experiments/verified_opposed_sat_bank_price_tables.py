"""Decode candidate rational certificates. The consuming solvers verify them against received counts."""

import json
from fractions import Fraction
from functools import cache
from pathlib import Path

from shared_first_sites_on_three_parallel_sat_cells import conditional_shells


def decoded(scale,prices,masses):
    if scale<1:
        raise ValueError("the conditional price denominator must be positive")
    return (tuple(Fraction(x,scale) for x in prices),
            {tuple(int(c,32) for c in t):Fraction(w,scale) for t,w in masses.items()})


@cache
def price_tables():
    source=json.loads(Path(__file__).with_name("opposed_sat_bank_price_certificates.json").read_text())
    typed,exchangeable={},{}
    for n,r,a,p,scale,prices,masses in source["typed"]:
        key=((conditional_shells(15,0,a,0,0),conditional_shells(15,0,15-a,0,p)),(n-r,r))
        value=decoded(scale,prices,masses)
        if key in typed and typed[key]!=value:
            raise ValueError("inconsistent repeated typed certificate")
        typed[key]=value
    for n,r,a,scale,prices,masses in source["exchangeable"]:
        key=(n,r,a,15-a,a%2)
        if key in exchangeable:
            raise ValueError("duplicate exchangeable certificate")
        exchangeable[key]=decoded(scale,prices,masses)
    return typed,exchangeable
