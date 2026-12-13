"""Compare the buffered center order with the literal one-hot algorithm."""
from collections import defaultdict
from random import Random
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def direct(records):
    incident = defaultdict(list)
    for i,(mask,_) in enumerate(records):
        while mask:
            bit = mask & -mask
            incident[bit].append(i)
            mask ^= bit
    centers = pinned = 0
    used = set()
    for bit in sorted(incident):
        if used.isdisjoint(incident[bit]):
            used.update(incident[bit])
            centers |= bit
            for j in incident[bit]:
                pinned |= records[j][0]
            yield centers,tuple(sorted(used)),pinned


def check():
    rng = Random(63271)
    trials = 0
    for n in (1,2,6,30,61,62,130,256):
        for _ in range(40):
            records = [(rng.getrandbits(n) or 1,rng.randrange(2)) for _ in range(rng.randrange(1,80))]
            records += records[:9]
            rng.shuffle(records)
            for length,answer in enumerate(direct(records),1):
                live = BufferedSitePrograms(records,n,length)
                assert (live.centers,live.changed,live.pinned)==answer
                trials += 1
            try:
                BufferedSitePrograms(records,n,length+1)
            except ValueError as e:
                assert "too few" in str(e)
            else:
                raise AssertionError("accepted a missing center")
    print("identical sorted buffer prefixes",trials,"and 320 missing-center rejections")
    n = 1444
    records = [(sum(1 << (j*n+i) for j in range(120)), i&1) for i in range(n)]
    out = BufferedSitePrograms(records,120*n,n)
    assert out.centers == (1<<n)-1 and out.pinned == (1<<(120*n))-1
    assert out.changed == tuple(range(n))
    print("all sorted centers and pins recovered on",120*n,"sites")


if __name__=="__main__":
    check()
