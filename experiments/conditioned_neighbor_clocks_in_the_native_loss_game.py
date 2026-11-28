"""Integrate silent-neighbor histories in the native Boolean-clock game."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_adaptive_private_row_native_deadline import GRID, bands
from check_cold_cycle_clock_game import SCALE, literal_mask, poisson, slab
from cold_selector_core_histories import adjacency
from sampler_cut_mixtures import mgg_edges


@cache
def horizontal_tail(z, needed):
    return sum(comb(4, j) * z**j * (1-z)**(4-j) for j in range(max(needed, 0), 5))


def duration_law(survival):
    """Mass of the number of nested cutoffs met, including none and all."""
    return tuple(a-b for a, b in zip((1, *survival), (*survival, 0)))


def guarded_run(length, cutoffs):
    """Joint filter durations at consecutive hosts on one regular torus row."""
    if length < 1 or not cutoffs or not all(left > right for left, right in
                                            zip((1, *cutoffs), (*cutoffs, 0))):
        raise ValueError("a run needs positive length and strictly decreasing cutoffs in (0,1)")
    single = duration_law(cutoffs)
    pair = Counter()
    for i, j in product(range(len(single)), repeat=2):
        counts = tuple(int(i > t) + int(j > t) for t in range(len(cutoffs)))
        pair[counts] += single[i]*single[j]
    prefixes = {((), boundary): weight for boundary, weight in pair.items()}
    for _ in range(length):
        following = Counter()
        for (prefix, left), prefix_weight in prefixes.items():
            for right, boundary_weight in pair.items():
                survive = [horizontal_tail(z, 5-l-r) for z, l, r in zip(cutoffs, left, right)]
                for duration, weight in enumerate(duration_law(survive)):
                    following[prefix+(duration,), right] += prefix_weight * boundary_weight * weight
        prefixes = following
    result = Counter()
    for (prefix, _), weight in prefixes.items():
        result[prefix] += weight
    assert sum(result.values()) == 1 and min(result.values()) >= 0
    return result


def local_grid(endpoint, cutoffs):
    return sorted({F(v) for v in (*GRID,*cutoffs,F(71,72),F(1,endpoint)) if v>=F(1,endpoint)},
                  reverse=True)


@cache
def compressed_slabs(left, right):
    rates = bands(left,right)
    return slab(False,rates,poisson(left,right)).split(' ',1)[1]


def bounds_at(binary, endpoint, cutoffs, profiles):
    grid = local_grid(endpoint,cutoffs)
    intervals = list(zip(grid,grid[1:]))
    prefix = [(l,r) for l,r in intervals if l>cutoffs[-1]]
    suffix = [(l,r) for l,r in intervals if l<=cutoffs[-1]]
    lines = ["0",str(len(suffix))]
    for l,r in suffix:
        lines.append("0 0 "+compressed_slabs(l,r))
    lines.append(str(len(profiles)))
    for durations in profiles:
        lines.append(str(len(prefix)))
        for l,r in prefix:
            mask = sum(1 << i for i,d in enumerate(durations)
                       if d and l<=F(71,72) and r>=cutoffs[d-1])
            lines.append("0 "+str(mask)+" "+compressed_slabs(l,r))
    output = check_output([str(binary),"--guarded-prefix"],input="\n".join(lines)+"\n",text=True)
    rows = [tuple(map(int,line.split())) for line in output.splitlines()]
    assert len(rows) == len(profiles) and all(len(row)==3 for row in rows)
    return dict(zip(profiles,rows))


def pin_profiles(cutoffs):
    return {(0,)*5+ds:p for ds,p in guarded_run(3,cutoffs).items()}


def benchmark(binary):
    cutoffs = F(2,3),F(1,2)
    pins = pin_profiles(cutoffs)
    bounds = bounds_at(binary,30,cutoffs,pins)
    first = sum(w*sum(bounds[p]) for p,w in pins.items())/(3*SCALE)

    cutoffs = F(4,5),F(3,5),F(2,5)
    pins = guarded_run(3,cutoffs)
    clauses = guarded_run(5,(cutoffs[1],))
    choices = [(0,)*5]+[tuple(2*int(j==i) for j in range(5)) for i in range(5)]
    profiles = [c+p for c in choices for p in pins]
    bounds = bounds_at(binary,36,cutoffs,profiles)
    second = 0
    for p,w in pins.items():
        for mask,q in clauses.items():
            usable = [choices[0]]+[choices[i+1] for i,b in enumerate(mask) if b]
            second += w*q*sum(max(bounds[c+p][r] for c in usable) for r in range(3))
    second /= 3*SCALE
    floors = tuple(int(v*10**9) for v in (first,second,
                                          first*F(30,36)**3,second*F(36,39)**3))
    assert floors == (272419, 184168, 157650, 144853)
    assert first*F(30,36)**3 > F(157,10**6)
    assert second*F(36,39)**3 > F(1446,10**7)
    return len(profiles),floors


def direct_guard_fixture():
    """Enumerate elementary clock bins independently of the boundary-pair recurrence."""
    observations = 0
    for length,bins in ((1,3),(1,4),(2,2)):
        cutoffs = tuple(F(bins-j,bins) for j in range(1,bins))
        # The first four clocks per host are its horizontal arms.
        # The last two clocks per boundary are shared between consecutive hosts.
        raw = 4*length
        arms = [list(range(4*i,4*i+4))+list(range(raw+2*i,raw+2*i+4))
                for i in range(length)]
        clock_count = raw+2*(length+1)
        seen = Counter()
        for outcome in product(range(bins),repeat=clock_count):
            durations = tuple(sorted((outcome[j] for j in star),reverse=True)[4] for star in arms)
            seen[durations] += 1
        total = bins**clock_count
        observations += total
        assert guarded_run(length,cutoffs) == {d:F(n,total) for d,n in seen.items()}
    law = guarded_run(3,(F(1,2),))
    marginal = sum(w for d,w in law.items() if d[0])
    assert marginal == F(93,256) and law[1,1,1] == F(2511,32768) > marginal**3
    return observations,law[1,1,1],marginal**3


def printed_host_fixtures():
    total = good = 0
    for side in (24,48,96,192):
        n = side**2//2
        graph = adjacency(2*n,mgg_edges(side))
        expected = Counter()
        for first,length in ((0,3),(3,5)):
            for j in range(length):
                index = first+j
                expected[(index,)] = 4+2*int(j==0)+2*int(j==length-1)
                if j+1<length:
                    expected[index,index+1] = 2
        valid = 0
        for center in range(n):
            hosts = [(center+i)%n for i in range(3)]+[n+(center+j)%n for j in range(-2,3)]
            incidence = {}
            for i,v in enumerate(hosts):
                for u in graph[v]:
                    incidence.setdefault(u,[]).append(i)
            if set(hosts).isdisjoint(incidence) and Counter(map(tuple,incidence.values())) == expected:
                valid += 1
        assert n-valid <= 140*side
        good += valid
        total += n
    assert good > 10000
    return total,good


@cache
def reference_jumps(origin, word, jumps):
    """Small labeled local game with fixed jump counts, scored directly from printed rows."""
    if not jumps:
        return F(int(word%8==0))
    force,following = jumps[0],jumps[1:]
    total = F(0)
    for bit in range(16):
        left = word & ~(1 << bit)
        right = left | (1 << bit)
        a,b = (reference_jumps(origin,v,following) for v in (left,right))
        if bit >= 8:
            total += b if force & (1 << (bit-8)) else min(a,b)
            continue
        moves = []
        for outside in range(16):
            old,new = (literal_mask(origin,v,outside) for v in (left,right))
            plus = (new & ~old).bit_count()
            minus = (old & ~new).bit_count()
            # Warm early sign test for this fixture alone, ties are fair.
            moves.append(b if plus>minus else a if plus<minus else (a+b)/2)
        total += min(moves)
    return total/16


def short_games(binary):
    rates = [(2,2) if p>m else (0,0) if p<m else (1,1) for p,m in product(range(8),repeat=2)]
    def phase(mask):
        ordinary = slab(False,rates,[0,SCALE]).split(' ',1)[1]
        return "0 "+str(mask)+" "+ordinary
    suffix = [phase(0)]
    masks = (0,1,16,32,64,128,255)
    tests = [(m,) for m in masks]+[(32,128),(255,0),(0,64)]
    lines = ["0","1",*suffix,str(len(tests))]
    for test in tests:
        lines.extend((str(len(test)),*(phase(m) for m in test)))
    output = check_output([str(binary),"--guarded-prefix"],input="\n".join(lines)+"\n",text=True)
    rows = [tuple(map(int,row.split())) for row in output.splitlines()]
    expected = [tuple(reference_jumps(r,0,test+(0,))*SCALE for r in range(3)) for test in tests]
    assert rows == expected and len(set(rows)) > 1
    return 3*len(tests),reference_jumps.cache_info().currsize


if __name__ == "__main__":
    print("elementary clock words, three-pin joint probability, independent product",*direct_guard_fixture())
    print("original target host neighborhoods, matching regular pattern",*printed_host_fixtures())
    with TemporaryDirectory() as directory:
        binary = Path(directory)/"clock_game"
        source = Path(__file__).with_name("cold_cycle_clock_game.cpp")
        run(["c++","-O3","-std=c++17",str(source),"-o",str(binary)],check=True)
        print("direct labeled jump games and conditional states",*short_games(binary))
        print("late profiles and native probability floors in billionths",*benchmark(binary))
