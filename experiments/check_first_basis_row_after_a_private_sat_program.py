"""Exercise the production 0.036 odds bracket on a prescribed, physically named first row."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, isqrt
from random import Random

from centering_the_odds_of_one_pinned_signed_sat_row import (
    CALIBRATION_ERROR, calibrated_profile, centered_coin,
)
from check_copy_costs_of_private_thermal_sat_programs import native_path, posterior
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, basis_addresses, read_tilted
from transporting_one_pinned_sector_of_the_retained_sat_law import image


class TwoSectorReader:
    def __init__(self, groups, masks, shifted_patterns, hot_mass, pools, offset=0):
        self.groups = groups
        self.masks = masks
        self.patterns = shifted_patterns
        self.hot = (1-hot_mass, hot_mass)
        self.pools = pools
        self.offset = offset
        self.calls = []

    def __call__(self, factors, address):
        counts = Counter()
        used = set()
        mass = list(self.hot)
        for j, (sign,weight) in zip(self.groups, factors, strict=True):
            # Pick distinct received occurrences of the requested scope and sign.
            # Both physical sign banks were decoded before specifying the frame.
            key = self.masks[j], sign
            raw_id = self.pools[key][counts[key]]
            assert raw_id not in used and 0 < weight <= 1
            used.add(raw_id)
            counts[key] += 1
            if weight != COLD:
                for i, v in enumerate(self.patterns):
                    if ((v>>j)&1) != sign:
                        mass[i] *= weight/COLD
        for (mask,sign), count in counts.items():
            j = self.masks.index(mask)
            for i,v in enumerate(self.patterns):
                if ((v>>j)&1) != sign:
                    mass[i] *= COLD**count
        selected = self.groups[address]
        sign, weight = factors[address]
        exact = sum(a for a,v in zip(mass,self.patterns) if ((v>>selected)&1) != sign)/sum(mass)
        self.calls.append((address, sign, weight, exact))
        return min(F(1),max(F(0),exact + self.offset))


def controls(decorated):
    rng = Random(27881+decorated)
    size, reader, _, masks, counts, outcomes, _ = native_path(decorated)
    sites = {v:i for i,v in enumerate(reader.checks.sites)}
    pools = defaultdict(list)
    for i,pivot in enumerate(reader.checks.pivots):
        mask = sum(1 << sites[abs(v)] for v in reader.checks.slots[pivot])
        pools[mask,(reader.target>>i)&1].append(i)
    assert len(pools)==2*len(masks) and set(map(len,pools.values()))=={40}
    basis_sites = [sites[names[0]] for names in reader.bundles]
    lifts = {shift:sum(((w>>j)&1)<<v for j,v in enumerate(basis_sites))
             for w,shift in enumerate(outcomes)}
    high = 1<<24
    low = F(1,high)
    error = CALIBRATION_ERROR
    assert F(high,1+high)-2*error > F(9279,10000)
    assert (1-2*(F(1,1+high)+error))*(F(high,1+high)-error)-error > F(8585,10000)
    assert (1-2*(F(1,1+high**2)+error))*(F(1,2)-error)-error > F(3945,10000)
    calls = cases = completed = 0
    exponents = set()
    frozen_gaps = []
    for first in range(len(masks)):
        order = [first]+[j for j in range(len(masks)) if j!=first]
        groups = [j for j in order for _ in range(counts[j])]
        rows = [masks[j] for j in groups]
        assert basis_addresses(rows)[0] == 0
        wrong = 1<<first
        right = ((1<<len(masks))-1)^wrong
        exponent = 8*(sum(counts)-2*counts[first])
        exponents.add(exponent)
        ratio = 1<<exponent
        variance = sum(c*c for c in counts)
        frozen_x = F(1,1+256**(isqrt(variance)//4))
        disagreements = []
        for shift,gauge in lifts.items():
            signs = [(shift>>j)&1 for j in groups]
            assert signs == [(m&gauge).bit_count()%2 for m in rows]
            patterns = (right^shift,wrong^shift)
            for x in (F(0), F(1,1+ratio), F(1,1+high*ratio)):
                # Extremal signed report perturbations on alternating settings.
                offset = error if (shift+first)%2 else -error
                oracle = TwoSectorReader(groups, masks, patterns, x, pools, offset)
                ordinary = posterior(x,ratio)
                queries = []

                def observe(tilt):
                    ans = read_tilted(signs, {}, 52, 0, tilt, oracle)
                    assert abs(ans-posterior(ordinary,tilt)) <= error
                    queries.append(tilt)
                    return ans

                if shift in (0,1) or first==0:
                    result = centered_coin(observe)
                    if x==0:
                        assert result == 0
                    elif ordinary == F(1,2):
                        assert result >= F(58,125)
                else:
                    assert observe(low) < F(1,2)
                    observe(F(high))
                assert queries[:2] == [low,high]
                assert oracle.calls[0][:3] == (0,signs[0],F(1,1<<32))
                assert oracle.calls[1][:3] == (0,1^signs[0],F(1,1<<16))
                assert oracle.calls[0][3] == posterior(ordinary,low)
                assert 1-oracle.calls[1][3] == posterior(ordinary,high)
                calls += len(queries)
                cases += 1
            if shift==1:
                for x in (F(0),F(1,1+ratio)):
                    oracle = TwoSectorReader(groups,masks,patterns,x,pools)
                    word,pins = calibrated_profile(rows,[0]*len(rows),len(sites),gauge,oracle,rng)
                    pattern = image(masks,word)
                    assert pattern in (right,wrong) and (x or pattern==right)
                    assert all(pins[i] == ((pattern >> groups[i])&1) for i in pins)
                    assert oracle.calls[0][0] == oracle.calls[1][0] == 0
                    completed += 1
            # Both hot programs are now independent of shift, including their labels.
            fixed = (0,(1<<len(masks))-1)
            responses = []
            for x in (F(0),frozen_x):
                oracle = TwoSectorReader(groups,masks,fixed,x,pools)
                responses.append(read_tilted(signs,{},52,0,low,oracle))
            assert responses[0] == signs[0]
            gap = abs(responses[1]-responses[0])
            score = sum(c*(2*((shift>>j)&1)-1) for j,c in enumerate(counts))
            if score>=0 and 4*score**2>=variance:
                assert gap >= F(256,257)
            disagreements.append(gap)
        average = sum(disagreements)/len(disagreements)
        assert average - 2*error >= F(3,32)*F(256,257)-2*error > F(1,50)
        frozen_gaps.append(float(average))
    return size,cases,calls,completed,sorted(exponents),(min(frozen_gaps),max(frozen_gaps))


def growing_paths():
    checks = 0
    for length in (5,17,32,63,128,251,512):
        retained = (26*30*(length+1)+24)//25
        light, heavy_count = divmod(retained,length)
        light_count = length-heavy_count
        assert 31 <= light <= light+1 <= 38
        variance = heavy_count*(light+1)**2+light_count*light**2
        favorable = second = fourth = total = 0
        for i in range(heavy_count+1):
            for j in range(light_count+1):
                mass = comb(heavy_count,i)*comb(light_count,j)
                score = (2*i-heavy_count)*(light+1)+(2*j-light_count)*light
                favorable += mass*int(score>=0 and 4*score**2>=variance)
                total += mass
                second += mass*score**2
                fourth += mass*score**4
                checks += 1
        assert total == 1<<length and favorable*32 >= 3*total
        assert second==total*variance
        assert fourth==total*(3*variance**2-2*(heavy_count*(light+1)**4+light_count*light**4))
    return checks


if __name__ == "__main__":
    print("Exact grouped frame counts through 512 edges",growing_paths(),flush=True)
    for decorated in (False,True):
        print("Printed clauses, designated brackets, reads, profiles, log2 ratios, frozen mean gaps",
              controls(decorated), flush=True)
