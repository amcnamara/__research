"""Literal coefficient, heat-bath, signed packet and original-verifier controls."""

from fractions import Fraction
from itertools import islice
from math import ceil, floor, prod
from random import Random

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber
from check_sampling_mostly_inactive_binary_matching_guards import complete_records, outer_weight
from check_sampling_the_full_weighted_guard_cover import literal_clause, literal_packet, literal_trace
from inactive_matching_guard_degree_scale import (
    AdjustedZeroGuard, InactiveLossCompiler, OrbitPacket, inactive_table,
    log_two_lower, orbit_ratio, original_gate_word)
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_the_full_weighted_guard_cover import NativeGuard, bit_index, scatter


def signs(row):
    return tuple(int(v < 0) for v in row)


def energy(row, old, z):
    a,b,c = (int(bool((old >> (abs(v)-1)) & 1) != (v > 0)) for v in row)
    return a*b-2*(a+b)*z+3*z+z*c


def loss(row, bits):
    return int(all(bool((bits >> (abs(v)-1)) & 1) != (v > 0) for v in row))


def poly_mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out


def poly_prod(polys):
    out = [1]
    for p in polys:
        out = poly_mul(out,p)
    return out


def native_coefficients():
    beta = 128
    table = inactive_table(beta)
    polynomials = [tuple((w >> ((28-j)*beta)) % (1 << beta) for j in range(29)) for w in table]
    raw = [list(p[:3]) for p in polynomials]
    assert all(p[0] == 1 and sum(p) == 256*3**13 for p in polynomials)
    assert [p[1] for p in polynomials] == [11+9*(x&1)+9*((x>>1)&1)+5*(x>>2) for x in range(8)]
    for b in (0,1,3,128,256):
        for x,p in enumerate(polynomials):
            bits = tuple((x >> i)&1 for i in range(3))
            actual = literal_clause((0,0,0),(0,*bits),b)
            assert sum(w << ((28-j)*b) for j,w in enumerate(p)) == actual
    residual = []
    for x in range(8):
        indices = [i for i in range(3) if (x>>i)&1]
        left = poly_prod([polynomials[x]]+[polynomials[0]]*(max(1,len(indices))-1))
        right = poly_prod([polynomials[1 << i] for i in indices] or [polynomials[0]])
        diff = [a-b for a,b in zip(left,right,strict=True)]
        assert diff[:2] == [0,0]
        residual.append(diff[2])
    assert residual == [0,0,0,-25,0,-1,-1,-27]
    spells = []
    for mask in range(1,8):
        a,b = (poly_prod([p for x,p in enumerate(polynomials) if (x&mask).bit_count()%2 == parity])
               for parity in (0,1))
        diff = [y-x for x,y in zip(a,b,strict=True)]
        leading = next(i for i,x in enumerate(diff) if x)
        spells.append((mask,leading,diff[leading]))
        for beta in (128,256,513):
            r = orbit_ratio(inactive_table(beta),mask)
            size = 1 << (leading*beta)
            assert abs((r-1)*size-diff[leading]) < 1
    assert spells[0] == (1,1,36) and spells[2] == (3,2,50)
    return raw,residual,spells


def base_word_mass(s, word):
    value = s.constant
    for plan in s.base:
        for step in plan.steps:
            # Each original factor occurs in only one bucket. The generated messages
            # are accounted for instead by using the conditional probabilities.
            low,high = step.masses(word & ~(1 << step.site),plan.multiply,plan.one)
            value *= Fraction((high if (word >> step.site)&1 else low),low+high)
        value *= plan.integer_lower
    return value


class ScriptedMap:
    """Two positive-probability proposals, first all ones and then all zeros."""

    def __init__(self, sampler, residual, cutoff):
        self.sampler = sampler
        self.residual = residual
        self.cutoff = cutoff
        self.visits = 0

    def randrange(self, limit):
        if limit == self.sampler.mark_denominator:
            self.visits += 1
            return int(self.visits != 1)
        if limit == self.residual.cutoff_size:
            return self.cutoff
        return 0 if self.visits == 0 else limit-1


def heat_bath():
    rng = Random(17219)
    atoms = tables = decisions = draws = 0
    for beta in (128,256):
        delta = Fraction(32,1 << (2*beta))
        for row in ((1,-2,3),(-1,3,-2)):
            s = AdjustedZeroGuard((row,),3,beta)
            f, = s.cross
            sites = tuple(sorted(s.fiber.graph))
            total = 0
            for j in range(1 << len(sites)):
                word = scatter(sites,j)
                t = Fraction(f.cutoff(word),f.cutoff_size)
                probability = Fraction(s.mark_denominator-1+t,s.mark_denominator)
                assert probability == (1+delta*t)/(1+delta)
                true = outer_weight(s,word)
                assert base_word_mass(s, word)*(1+delta*t) == true
                total += true
                atoms += 1
            assert total == literal_trace((row,),3,beta,guard_word=0)[0]
            tables += 1
            own = sum(1 << i for i in s.orders[0])
            outside = tuple(v for v in sites if not ((own>>v)&1))
            exts = [scatter(outside,x) for x in range(1 << len(outside))]
            cuts = [f.cutoff(own | x) for x in exts]
            assert min(cuts) < max(cuts)
            candidates, parents = s.update_map(0,ScriptedMap(s,f,min(cuts)))
            assert candidates[0][0] == own and candidates[1][0] == 0 and parents == (1,2)
            for ext,cut in zip(exts,cuts,strict=True):
                assert s.resolve(candidates,ext) == (own if cut > min(cuts) else 0)
                decisions += 1
            if beta == 256:
                draws += len(complete_records(s,2,rng,check_atom=True))
            else:
                w,choices = s.draw(rng)
                decoder = GuardDecoder(s.native.parent)
                assert decoder.decode(s.native.matching(w,choices,decoder)).cost == s.native.energy(w,choices)
                draws += 1
        rows = ((-1,3,2),(-2,4,1),(1,-3,-4))
        s = AdjustedZeroGuard(rows,4,beta)
        w,choices = s.draw(rng)
        decoder = GuardDecoder(s.native.parent)
        assert decoder.decode(s.native.matching(w,choices,decoder)).cost == s.native.energy(w,choices)
        draws += 1
    return atoms,tables,decisions,draws


def constant_word(native, x):
    return sum(1 << (v-1) for i in range(native.parent.variables) if (x >> i)&1
               for v in native.parent.copies[i+1])


def signed_packets():
    beta = 256
    ratio_checks = defects = 0
    rng = Random(68220)
    for mask,preferred,k in ((1,0,1),(1,1,1),(3,0,1),(3,1,2)):
        packet = OrbitPacket((1,2,3),mask,preferred,k)
        rows = tuple(row for row,n in packet.row_types() for _ in range(n))
        native = NativeGuard(rows,3,beta)
        fiber = GuardFiber(native,0)
        read = lambda w: prod(t.weights[bit_index(t.sites,w)] for t in fiber.tables)
        ratio = orbit_ratio(inactive_table(beta),mask)
        base = read(0)
        num = literal_packet((0,0),(0,1),beta)
        den = literal_packet((1,0),(0,1),beta)
        for x in range(8):
            w = constant_word(native,x)
            dq = int((x&mask).bit_count()%2 == preferred)-int(preferred == 0)
            assert Fraction(read(w),base)*Fraction(num,den)**x.bit_count() == ratio**(k*dq)
            ratio_checks += 1
        w,choices = native.complete(constant_word(native,5),rng)
        decoder = GuardDecoder(native.parent)
        matching = native.matching(w,choices,decoder)
        assert decoder.decode(matching).cost == native.energy(w,choices)
        assert original_gate_word(decoder,matching,3) == 5
    # Sum every alignment of one changed lane on the eight genuine translations,
    # with two NONconstant exterior lanes. Divide by the same gate-bit reference.
    rows = tuple(row for row,_ in OrbitPacket((1,2,3),1,1,0).row_types())
    native = NativeGuard(rows,3,beta)
    fib = GuardFiber(native,0)
    copies = tuple(v-1 for v in native.parent.copies[1])
    zone = set(copies)
    touched = [t for t in fib.tables if not zone.isdisjoint(t.sites)]
    for exterior in (0,sum(1 << (v-1) for vs in native.parent.copies[2:4] for i,v in enumerate(vs) if i%3)):
        weight = lambda w: prod(t.weights[bit_index(t.sites,w|exterior)] for t in touched)
        for b in (0,1):
            ground = weight(sum(1 << v for v in copies)*b)
            off = sum(weight(scatter(copies,i)) for i in range(1 << len(copies))
                      if i%2 == b and i not in (0,(1 << len(copies))-1))
            assert (off << (10*len(rows))) < ground
            defects += (1 << (len(copies)-1))-1
    return ratio_checks,defects


def compiler_control():
    # Work with the exact integer multiplicities of the full original-temperature
    # writer. Intervals below include the complete logarithmic price of each orbit.
    beta = 256
    masks = [tuple((1-2*((s >> i)&1))*(i+1) for i in range(3)) for s in range(8)]
    totals = []
    quantum = 1 << 20
    for rows in ((masks[3],),tuple([masks[0]]*8),tuple(masks)):
        c = InactiveLossCompiler(rows,beta=beta)
        assert c.names <= 24*len(rows) and len(c.packets) == 8*len(rows)+c.logical
        counts = c.row_counts()
        deg = c.degrees()
        assert sum(deg.values()) == 3*sum(counts.values())
        assert all(len(set(map(abs,row))) == 3 and count>0 for row,count in counts.items())
        assert all(d>=8 and d%2 == 0 and d < 1 << (2*beta+35) for d in deg.values())
        prefix = [row for row,k in c.packets[0].row_types() for _ in range(min(k,8))][:8]
        assert list(islice(c.printed_rows(),8)) == prefix
        ranges = []
        for p in c.packets:
            r = c.ratios[p.mask]
            lower,upper = p.repeats*(1-1/r),p.repeats*(r-1)
            assert upper-lower < 1 and p.repeats <= 256 << (2*beta)
            ranges.append((floor(quantum*lower),ceil(quantum*upper)))
        log2 = log_two_lower(beta)
        # Upper bound the tail of the geometric series for log(2).
        terms = beta.bit_length()+2
        tail = Fraction(9,4*(2*terms+1)*3**(2*terms+1))
        assert (beta-1)*tail < Fraction(1,16)
        gate_lo = floor(quantum*((beta-1)*log2-Fraction(2,1 << beta)))
        gate_hi = ceil(quantum*((beta-1)*(log2+tail)+Fraction(2,1 << beta)))
        surfaces = []
        for x in range(1 << c.logical):
            lo = -x.bit_count()*gate_hi
            hi = -x.bit_count()*gate_lo
            for p,(l,h) in zip(c.packets,ranges,strict=True):
                parity = sum((x >> (v-1))&1 for v in p.names[:p.mask.bit_count()]) % 2
                if parity == p.preferred_parity:
                    lo += l
                    hi += h
            e = sum(energy(row,x,(x >> (c.old_names+j))&1) for j,row in enumerate(rows))
            old_loss = sum(loss(row,x) for row in rows)
            assert e >= old_loss
            if x == c.auxiliary_word(x % (1 << c.old_names)):
                assert e == old_loss
            surfaces.append((lo,hi,e,old_loss))
        origin = surfaces[0]
        for lo,hi,e,old in surfaces:
            ideal = 4*c.strength*(origin[2]-e)*quantum
            assert ideal-16*len(rows)*quantum < lo-origin[1] <= hi-origin[0] < ideal+16*len(rows)*quantum
        winner = max(range(len(surfaces)),key=lambda x:surfaces[x][0])
        measured = sum(loss(row,winner) for row in c.original)
        optimum = min(sum(loss(row,x) for row in rows) for x in range(8))
        assert measured == optimum
        totals.append((len(rows),len(surfaces),sum(counts.values()).bit_length(),measured))
    assert [s[-1] for s in totals] == [0,0,1]
    return totals


if __name__ == "__main__":
    print("native coefficient certificates",native_coefficients(),flush=True)
    print("full heat baths, clamped partitions, forced decisions, complete draws",heat_bath(),flush=True)
    print("literal signed orbit ratios and nonconstant alignment terms",signed_packets(),flush=True)
    print("old clauses, scored full logical assignments, printed row-count bits, verified loss",compiler_control(),flush=True)
