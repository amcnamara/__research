"""Exhaustive affine-cube controls for Sidon labels with sparse tag errors."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

from folded_literal_advice import field_product


def linear_spaces(n):
    """All binary subspaces, each in its unique reduced row-echelon basis."""
    for rank in range(n+1):
        for pivots in combinations(range(n),rank):
            free = [(row,col) for row,p in enumerate(pivots) for col in range(p+1,n) if col not in pivots]
            for value in range(1 << len(free)):
                basis = [1 << p for p in pivots]
                for j,(row,col) in enumerate(free):
                    basis[row] |= (value >> j & 1) << col
                span = [0]
                for a in basis:
                    span += [v^a for v in span]
                yield span


def cosets(n, span):
    seen = set()
    for offset in range(1 << n):
        if offset not in seen:
            h = [offset^v for v in span]
            seen.update(h)
            yield offset,h


def dictionaries(classes):
    layers = [sum(1 << x for x in c) for c in classes]
    return [sum(layer for j,layer in enumerate(layers) if subset >> j & 1) for subset in range(16)]


def macro_labels():
    # GF(4)=F2[t]/(t^2+t+1), with the full four-bit representation of (t,t^3).
    def mul(x,y):
        return field_product(x,y,7)
    labels = [x | mul(mul(x,x),x) << 2 for x in range(4)]
    assert len(set(a^b for a,b in combinations(labels,2))) == 6
    return labels


def exact_checks(labels):
    classes = [[x] for x in labels]
    all_dicts = dictionaries(classes)
    tested = equality = maximum = 0
    for u in linear_spaces(4):
        for _,h in cosets(4,u):
            mask = sum(1 << v for v in h)
            for dictionary in all_dicts:
                count = (mask & dictionary).bit_count()
                assert count*(count-1) <= 2*(len(u)-1)
                equality += int(count > 1 and count*(count-1) == 2*(len(u)-1))
                maximum = max(maximum,count)
                tested += 1
    assert maximum == 4 and equality > 0
    return tested,equality


def physical(point):
    # In GF(4) the top bit of t^3 always vanishes. Repeat its three varying
    # tag coordinates five times inside the physical 15-bit readout.
    # The three other latent bits flip one physical site in each run.
    raw = 0
    for j in range(3):
        raw |= ((31 if point >> j & 1 else 0) ^ (point >> (3+j) & 1)) << (5*j)
    return raw


def robust_checks(labels):
    n = 6
    points = [physical(x) for x in range(1 << n)]
    assert len(set(points)) == 64
    assert all(points[a]^points[b] == points[a^b] for a,b in product(range(64),repeat=2))
    centres = [physical(x) for x in labels]
    classes = [[x for x,w in enumerate(points) if (w^c).bit_count() <= 1] for c in centres]
    assert all(len(c)==4 for c in classes)
    ordered_by_difference = defaultdict(set)
    for s,t in product(range(4),repeat=2):
        for x,y in product(classes[s],classes[t]):
            offset = x^y
            if s == t:
                assert points[offset].bit_count() <= 2
            else:
                ordered_by_difference[offset].add(tuple(sorted((s,t))))
                assert points[offset].bit_count() > 2
    assert all(len(s) == 1 for s in ordered_by_difference.values())

    all_dicts = dictionaries(classes)
    checks = nspaces = ncosets = nongroup_balls = 0
    max_ratio = Fraction()
    for u in linear_spaces(n):
        nspaces += 1
        ball = [x for x in u if points[x].bit_count() <= 2]
        volume = len(ball)
        nongroup_balls += any((x^y) not in ball for x,y in combinations(ball,2))
        # Independently make a maximal 4-separated net and verify both the
        # resulting cover and the disjoint translates of the radius-2 ball.
        net = []
        for x in u:
            if all((points[x]^points[c]).bit_count() > 4 for c in net):
                net.append(x)
        covered = {x for c in net for x in u if (points[c]^points[x]).bit_count() <= 4}
        assert covered == set(u)
        packed = {c^b for c in net for b in ball}
        assert len(packed) == len(net)*volume <= len(u)
        for start,h in cosets(n,u):
            ncosets += 1
            physical_ball = sum((points[start]^points[x]).bit_count() <= 2 for x in h)
            assert physical_ball == volume
            mask = sum(1 << x for x in h)
            for dictionary in all_dicts:
                count = (dictionary & mask).bit_count()
                assert count**2 <= count*volume + 2*volume*(len(u)-volume)
                assert count**2 <= 3*len(u)*volume
                assert 7*count**2 <= 16*len(u)*volume
                if volume == 1:
                    assert count*(count-1) <= 2*(len(u)-1)
                max_ratio = max(max_ratio,Fraction(count**2,len(u)*volume))
                checks += 1
    assert nspaces == 2825 and ncosets == 26387 and nongroup_balls
    return checks,nspaces,ncosets,nongroup_balls,max_ratio


def small_bias_target():
    # A genuinely nonuniform seed law excludes the precise target. It still
    # has an exact moment comparison sufficient to find a nearby physical word.
    n = 6
    target = 5
    true = list(range(1 << n))
    seeds = [x for x in true if x != target]
    epsilon = max(Fraction(abs(sum((-1)**((s&x).bit_count()) for x in seeds)),len(seeds))
                  for s in range(1,1 << n))
    assert epsilon == Fraction(1,63)
    d = [(physical(x)^physical(target)).bit_count() for x in true]
    feature = [Fraction(15-r,15) for r in d]
    near_radius = 1
    density = Fraction(sum(r <= near_radius for r in d),len(true))
    assert density == Fraction(1,16)
    for t in range(1,13):
        moment = [f**t for f in feature]
        uniform = sum(moment)/len(true)
        biased = sum(moment[x] for x in seeds)/len(seeds)
        spectrum = [sum(v*(-1)**((s&x).bit_count()) for x,v in zip(true,moment))/len(true)
                    for s in true]
        assert sum(map(abs,spectrum)) <= 1
        assert abs(biased-uniform) <= epsilon*sum(map(abs,spectrum[1:]))
        assert uniform >= density*Fraction(15-near_radius,15)**t
    t = 11
    # Under the hypothesis that all candidate distances are at least five,
    # their t-th match moment would be at most (10/15)^t.
    assert density*Fraction(14,15)**t-epsilon > Fraction(10,15)**t
    closest = min(d[x] for x in seeds)
    assert 0 < closest < 5
    return epsilon,closest


def dual_rank_control():
    cases = represented = mixed = 0
    for u in linear_spaces(6):
        words = [physical(x) for x in u]
        # Enumerate whole classes of repeated row forms. Once one copy is
        # retained, retaining the others costs no rank and improves the score.
        groups = defaultdict(int)
        for i in range(15):
            signature = sum(((x >> i) & 1) << j for j,x in enumerate(words))
            groups[signature] |= 1 << i
        zero_rows = groups.pop(0,0)
        choices = []
        for keep in product((False,True),repeat=len(groups)):
            mask = zero_rows | sum(group for take,group in zip(keep,groups.values()) if take)
            rank = len({x & mask for x in words}).bit_length()-1
            choices.append((rank,15-mask.bit_count(),mask))
        for radius in (1,2):
            short = [x for x in words if x.bit_count() <= radius]
            active = sum(1 << i for i in range(15)
                         if 4*sum((x >> i) & 1 for x in short) > len(short))
            low_rank = len({x & ~active for x in words}).bit_length()-1
            assert active.bit_count() <= 4*radius
            # 2^(4(1-h_2(1/4))) = 27/16, so no log rounding is needed.
            assert 27**low_rank * len(short)**4 <= 16**low_rank * len(words)**4
            cap = 0
            while 27**cap * len(short)**4 < 16**cap * len(words)**4:
                cap += 1
            for ell in {max(1,cap), max(1,low_rank)}:
                rank,omitted,mask = min(choices, key=lambda t: 4*radius*t[0]+ell*t[1])
                assert 4*radius*rank+ell*omitted <= 8*radius*ell
                assert rank <= 2*ell and omitted <= 8*radius
                offset = 0b100101011010001
                affine = [x^offset for x in words]
                representatives = {x & mask:x for x in affine}
                assert len(representatives) == 1 << rank
                assert all((x^representatives[x & mask]).bit_count() <= omitted for x in affine)
                cases += 1
                represented += len(affine)
                mixed += bool(rank and omitted)
    assert mixed
    return cases,represented,mixed


if __name__ == "__main__":
    labels = macro_labels()
    count,tight = exact_checks(labels)
    print(f"Exact: {count} chart/dictionary choices, {tight} nontrivial tight Sidon counts.")
    cases,spaces,charts,nongroup,ratio = robust_checks(labels)
    print(f"Robust: {cases} choices, {charts} affine charts, {spaces} net checks, "
          f"{nongroup} non-subspace balls, max |W|^2/(|U|B)={ratio}.")
    eps,dist = small_bias_target()
    print(f"12 Hamming moment comparisons at exact bias {eps}; nearest seed distance {dist}.")
    caps,images,mixed = dual_rank_control()
    print(f"{caps} exact dual-rank tradeoffs, {images} affine image approximations, "
          f"{mixed} optimizers both kept positive rank and omitted rows.")
