"""Check the actual joined printer, the marked odds, and noisy dependent outer port systems."""

from collections import Counter
from fractions import Fraction as Q
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_recovering_signed_five_row_paths import canonical_rows, scramble
from check_sampling_signed_projective_line_quartets import Choices
from decoding_mutually_dependent_projective_port_blocks import JoinedProjectiveLines, OuterLineLaw
from gluing_independent_points_of_projective_quartets import print_named_blocks
from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import COLD
from winding_at_signed_five_row_junctions import thermal_table


def join_signed_blocks(outer, signs, rng):
    """Choose independent private gauges and arbitrary local locations of each marked line."""
    inner = ProjectiveLines(4)
    specs = []
    for j,line in enumerate(outer.lines):
        a,b = rng.sample(range(1,16),2)
        ports = (a,b,a^b)
        gauge = rng.randrange(1<<15)
        measured = sum(gauge>>(v-1)&1 for v in ports)%2
        gauge ^= (measured^(signs>>j&1)) << (a-1)
        specs.append((dict(zip(ports,line)),inner.syndrome(gauge)))
    rows,_ = print_named_blocks(4,specs)
    rows = list(rows)
    rng.shuffle(rows)
    return rows


def spread(g):
    dim = g.order.bit_length()-1
    assert dim%2==0
    def times_w(x):
        return sum(((x>>(2*k+1)&1) | ((x>>(2*k)^x>>(2*k+1))&1)<<1) << (2*k) for k in range(dim//2))
    return {g.line_index(x,times_w(x)) for x in range(1,g.order)}


def local_partitions(t,dec):
    g = ProjectiveLines(4)
    h0,h1,h2,h3 = thermal_table(dec,t)
    good,bad = 16*h1**3*h3,16*h0*h2**3
    hist = [Counter(),Counter()]
    for parity in range(2):
        for rest in range(1<<12):
            hist[parity][g.syndrome(8*rest+parity).bit_count()] += 1
    return [sum(n*good**(35-j)*bad**j for j,n in bin.items()) for bin in hist]


def finite_native():
    rng = Random(774)
    g = ProjectiveLines(3)
    signs = g.syndrome(85)^1
    rows = join_signed_blocks(g,signs,rng)
    hist = Counter((g.syndrome(x)^signs).bit_count() for x in range(1<<7))
    scored = draws = checks = 0
    for dec in (False,True):
        t=Q(2,3)
        w0,w1 = local_partitions(t,dec)
        model = JoinedProjectiveLines(rows,dec,t)
        assert model.transfer.fixed_anchor == (w0,w1)
        exact = 2*sum(n*w0**(7-j)*w1**j for j,n in hist.items())
        assert model.relative_partition(Q(1,200)) == exact
        sources = model.minimizing_sources()
        assert direct_loss(rows,sources) == 7*min(hist) == 7
        for word in range(128):
            source = model._sources(word)
            assert direct_loss(rows,source)==7*model.outer.loss(word)
            checks += 1
        observed,_ = scramble(rows,dec,rng)
        received = JoinedProjectiveLines.from_printed(observed,t)
        assert received.relative_partition(Q(1,200)) == exact
        full = received.minimum_word()
        assert direct_loss(observed,full)==7
        for _ in range(2):
            full = received.sample_exact(rng)
            assert set(full)=={abs(v) for row in observed for v in row}
            assert direct_loss(observed,full)>=7
            draws += 1
        scored += 3*len(observed)
        flat = JoinedProjectiveLines(rows,dec,1)
        assert flat.relative_partition(Q(1,3)) == 1 << len(flat.sample_exact(rng))
    return checks,draws,scored


def growing_join():
    rng = Random(180993)
    results = []
    for dimension in (4,6):
        g = ProjectiveLines(dimension)
        errors = sum(1 << i for i in spread(g))
        frame = rng.getrandbits(g.points)
        signs = g.syndrome(frame)^errors
        rows = join_signed_blocks(g,signs,rng)
        model = JoinedProjectiveLines(rows,False,COLD)
        e = errors.bit_count()
        assert model.outer.certified and model.outer.degree==1
        assert model.outer.minimum==e and e>g.order//4-1
        if not model.outer.small:
            assert model.outer.den==1<<g.points
        factors = model.partition_factors(Q(1,1000))
        assert factors[0]==(2*g.order,1) and factors[-1]==(model.transfer.ratio,e)
        sources = model.minimizing_sources()
        assert direct_loss(rows,sources)==7*e
        full = model.minimum_word()
        assert direct_loss(canonical_rows(rows,False),full)==7*e
        full = model.sample_exact(rng)
        assert direct_loss(rows,full)==7*e and direct_loss(canonical_rows(rows,False),full)>=7*e
        results.append((g.points,e,len(rows),len(full),7*e))
    return results


def high_error_degrees():
    rng = Random(4495)
    results = []
    checked = 0
    for dim in (5,6,7,8):
        g = ProjectiveLines(dim)
        limit = g.order//8
        errors = sum(1<<j for j,line in enumerate(g.lines) if max(line)<limit)
        frame = rng.getrandbits(g.points)
        signs = g.syndrome(frame)^errors
        law = OuterLineLaw(g,signs,Q(1,64))
        assert law.certified and law.degree==limit//2-1 and law.errors==errors
        assert law.minimum==(limit-1)*(limit-2)//6
        for _ in range(200):
            mask = rng.getrandbits(g.points)
            j = min((mask^c).bit_count() for c in g.linear)
            assert 6*(law.loss(law.center^mask)-law.minimum)>=(g.order-12*law.degree)*j
            checked += 1
        results.append((g.points,law.minimum,law.degree))
    g = ProjectiveLines(5)
    bad = 0
    for j,line in enumerate(g.lines):
        if 1 in line and bad.bit_count()<7:
            bad |= 1<<j
    try:
        OuterLineLaw(g,bad,Q(1,100))
    except ValueError as exc:
        assert "incident-error" in str(exc)
    else:
        raise AssertionError("uncertified point-star concentration accepted")
    # On a moderate exact odds, force the nontrivial cutoff rather than dropping all defects.
    law = OuterLineLaw(g,0,Q(1,16))
    assert law.relative_orbit_sum(Q(1,1000000)) == 1+31*law.ratio**15
    class Trial(Choices):
        def choice(self,values):
            return values[self.randrange(len(values))]
    tails = 0
    for x in range(9):
        for y in range(x,9):
            mask = (1 << x) | (1 << y)
            script = Trial([1-(mask>>i&1) for i in range(g.points)])
            assert law.sample(script)==mask
            j = mask.bit_count()
            prob = law.ratio**law.loss(mask)*law.den**j
            assert 0<prob<=1 and prob*Q(1,law.den**j)==law.ratio**law.loss(mask)
            tails += 1
    return results,checked,tails


if __name__ == "__main__":
    print("joined conditional minima, full received draws and literal micro rows",finite_native(),flush=True)
    print("spread joins beyond the unique radius: shared points, errors, rows, full sites, minimum",growing_join(),flush=True)
    print("quadratically many errors with bounded local degree and random defect checks",high_error_degrees(),flush=True)
