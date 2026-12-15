"""Two private verifier controls. The last tape bit is guessed by the prover."""
from fractions import Fraction as F
from math import log, log2


def rare(r):
    # First prover message is a uniform (r-1)-bit string a. By symmetry
    # fix a=0. The verifier returns the equality of its tail and a.
    # The simulator predicts the last bit perfectly just on equality.
    # All tape checks and the public prefix law still agree exactly.
    d = F(1, 1 << (r-1))
    tv = gap = win = 0
    joint = {}
    for match in range(2):
        for guess in range(2):
            for bit in range(2):
                real = (d if match else 1-d)/4
                sim = (2*real*(guess==bit)) if match else real
                joint[match,guess,bit] = sim
                tv += abs(sim-real)/2
                win += sim * (guess==bit)
                if sim:
                    assert sim/real == 1+match
                    gap += sim * match
    for match in range(2):
        for guess in range(2):
            assert sum(joint[match,guess,b] for b in range(2))==(d if match else 1-d)/2
    # Inverting the simulator for the last bit can always be wrong on
    # equality and still cost d averaged over its input prefixes.
    # A failed posterior on equality can output the opposite final bit.
    wrong = dict(joint)
    for guess in range(2):
        wrong[1,guess,guess] = 0
        wrong[1,guess,1-guess] = d/2
    assert sum(abs(wrong[key]-mass) for key,mass in joint.items())/2 == d
    worst = max(abs(wrong[1,g,g]-joint[1,g,g])/(d/2) for g in range(2))
    assert worst == 1
    assert gap == d and tv == d/2 and win == F(1,2) + tv
    print("tape",r,"joint budget",gap,"worst posterior TV",worst,"view TV",tv)


def hidden(t):
    # t fair verifier bits. In S each prover answer predicts the next
    # private bit with probability 3/4. A dummy acknowledgment follows.
    # Even the unconditional tape distribution and all prefix checks pass.
    real = F(1,4**t)
    tv = 0
    for tape in range(1<<t):
        row = 0
        for answers in range(1<<t):
            right = t-(answers^tape).bit_count()
            sim = F(3**right, 8**t)
            row += sim
            tv += abs(sim-real)/2
        assert row == F(1,2**t)
    k = t*(1+0.75*log2(0.75)+0.25*log2(0.25))
    assert tv**2 <= k*log(2)/2
    print("hidden tape",t,"view TV",tv,"entropy deficit in bits",round(k,7))


if __name__=="__main__":
    for r in (2,6,20,129):
        rare(r)
    for t in (1,3,7):
        hidden(t)
