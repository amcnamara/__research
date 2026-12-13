"""Compare the sparse path to the older ordered row scan at the actual affine interface."""

from hashlib import sha256
from itertools import product
from random import Random
from types import FunctionType

from binary_features_in_the_measured_planar_sat_reference import (
    _feature_rows,feature_expressions)


def scan(columns,height):
    for i in range(height):
        yield sum(((column>>i)&1)<<j for j,column in enumerate(columns))


legacy = FunctionType(feature_expressions.__code__,
                      dict(feature_expressions.__globals__,_feature_rows=scan))


def call(fn,columns,target):
    try:
        return tuple(fn(columns,target))
    except ValueError as exc:
        assert str(exc)=="inconsistent feature parities"
        return None


def check(columns,targets):
    original = tuple(columns)
    for target in targets:
        height = max([target.bit_length(),*(c.bit_length() for c in columns)])
        assert list(_feature_rows(columns,height))==list(scan(original,height))
        answer = call(feature_expressions,columns,target)
        assert answer==call(legacy,original,target) and tuple(columns)==original
        if answer is not None:
            for i,row in enumerate(scan(original,height)):
                x = 0
                for j,w in enumerate(answer):
                    if (row>>j)&1:
                        x ^= w
                assert x==(target>>i)&1
        yield int(answer is None)


def controls():
    high = 1<<154
    count = bad = 0
    for n in range(5):
        for columns in product((0,1,high,high|1),repeat=n):
            for rejected in check(columns,(0,1,2,high,high|1,high|2,2*high)):
                count += 1
                bad += rejected
    print("zero and duplicate cases",count,bad)
    rng = Random(1701)
    count = bad = 0
    for h in (7,126,127,128,129,241,512):
        for size in (8,31):
            for copies in (1,2,4,5):
                for weight in (1,h//8,h//8+1,h//2):
                    cols = [sum(1<<i for i in rng.sample(range(h),weight))
                            for _ in range(size)]
                    cols.extend([0,cols[0]]*copies)
                    y = 0
                    for x in cols[::3]:
                        y ^= x
                    for rejected in check(cols,(y,1<<h,(1<<(h-1))^y)):
                        count += 1
                        bad += rejected
    for rejected in check((-1,0,3,high),(0,high,-1,high|1)):
        count += 1
        bad += rejected
    print("density and length boundaries",count,bad)
    # Force an independent high target after the last actual equation.
    cols = tuple((1<<i)|(1<<(i+1)) for i in range(4096))
    expected = [(i%2) for i in range(4096)]
    y = 0
    for b,c in zip(expected,cols,strict=True):
        if b:
            y ^= c
    assert feature_expressions(cols,y)==expected
    assert call(feature_expressions,cols,y|(1<<4097)) is None
    print("long chain",len(cols),sha256(bytes(expected)).hexdigest())


if __name__=="__main__":
    controls()
