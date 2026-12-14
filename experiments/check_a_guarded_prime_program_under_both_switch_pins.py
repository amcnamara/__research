"""All signed rows of a reduced false and a true switch trial.

The 47-letter circuit separately tests the inner gate transfer. Neither
finite contradiction is claimed to have the asymptotic sparsity property.
"""
from collections import Counter
from itertools import product
from math import comb

from check_binary_pin_degree_on_a_fixed_prime_thirteen_host import test as stream
from check_signed_joint_pins_on_five_parallel_planes import circuit, formula
from check_all_joint_pins_and_the_cost_of_one_common_signed_table import nonexpanding


def guard(a,b,c,y,s=1,z=2):
    return ((-s,a,y), (-y,s,z), (-y,-a,z), (-y,b,c))


def algebra():
    for s,a,b,c,y in product(range(2), repeat=5):
        bits = {1:s, 2:0, 3:a, 4:b, 5:c, 6:y}
        good = all(any(bits[abs(x)] == int(x>0) for x in row) for row in guard(3,4,5,6))
        assert good == (y == s*(1-a) and (not s or bool(a or b or c)))


def switched(bad):
    # Three old bits at 5,6,7. Bit 1 is the trial, and 2..4 form a fresh pad.
    old = [tuple(i*x for i,x in enumerate(sign,5)) for sign in product((-1,1),repeat=3)]
    if not bad:
        old.pop()     # allows exactly 000
    n = 7+len(old)
    new = [tuple(-x if b else x for x,b in zip((2,3,4),bits))
           for bits in product((0,1), repeat=3) if any(bits)]
    new += [(-x,1,2) for x in range(5,8)]
    image = {1:1, 2:-1, 3:-1, 4:-1, 5:5, 6:6, 7:7}
    expected = Counter()
    for y,(a,b,c) in enumerate(old,8):
        image[y] = -a
        new.extend(guard(a,b,c,y))
        expected[tuple(sorted((-a,-b,-c)))] += 1
    for active in (False, True):
        words = 0
        for other in product(range(2), repeat=n-1):
            bits = (0,int(active),*other)
            words += all(any(bits[abs(x)] == int(x>0) for x in row) for row in new)
        assert words == int(not (bad and active))
        print("blocked, switch, actual solutions", bad, active, words)
    print("outer order, variables, clauses", n, 1081*comb(n,3)+3, 197519*comb(n,3)+7)
    stream(n,new,image,expected,1729+bad)


def inner(changed):
    rows, center, _ = formula(circuit(47),47,123,changed)
    s = len(center)+1
    z = s+1
    fail = 0
    for y,(a,b,c) in enumerate(rows,z+3):
        assert len({abs(a),abs(b),abs(c)}) == 3 and max(abs(a),abs(b),abs(c)) < s
        # At s = 0 take every named bit zero. At s = 1 map y to NOT a.
        # The only nonzero failure product is that of the original triple.
        original = (a,b,c)
        def true(x):
            return center[abs(x)] == int(x>0)
        value = {s:True, z:False, y:not true(a)}
        def trial(x):
            return value[abs(x)] == (x>0) if abs(x) in value else true(x)
        g = guard(a,b,c,y,s,z)
        assert all(any(x<0 for x in r) for r in g)
        wrong = tuple(not any(trial(x) for x in r) for r in g)
        assert wrong == (False,False,False,not any(true(x) for x in original))
        fail += wrong[-1]
    assert fail == int(changed)
    n = 4+len(center)+len(rows)
    assert (len(rows),n) == (1031825,1032742)
    print("47-letter circuit, shifted, center losses, guarded rows",
          changed, fail, 7+len(center)+4*len(rows))


if __name__ == "__main__":
    algebra()
    for blocked in (False, True):
        switched(blocked)
    nonexpanding()
    inner(False)
    inner(True)
