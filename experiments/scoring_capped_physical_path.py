"""Exact checks for pinned flags, polymer counts and relative capped scores."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def parts(mask):
    item = mask
    while item:
        yield item
        item = (item - 1) & mask
    yield 0


def components(adjacency, mask):
    while mask:
        reached = mask & -mask
        pending = reached
        while pending:
            i = (pending & -pending).bit_length()-1
            pending ^= 1 << i
            new = adjacency[i] & mask & ~reached
            pending |= new
            reached |= new
        yield reached
        mask ^= reached


def pinned_charts():
    # B0 and B1 are the first two vertices. The cap permits at most one of
    # S0,S1 in each component. Changing a mark can join the two selectors.
    adjacency = (0b00110, 0b01001, 0b10001, 0b10010, 0b01100)
    n, blocks, p, rate = 3, (3, 4), F(1, 5), F(1, 13)
    epsilon = 2*p
    checks = 0
    allowed = {mask for mask in range(32)
               if all((c & 12) != 12 for c in components(adjacency, mask))}

    def relative(mask, word, signing):
        value = F(1)
        for j in (0, 1):
            if mask >> (2+j) & 1:
                value *= rate * F(1+((word >> j ^ signing >> j) & 1), 2)
        if mask & 16:
            value *= rate * F(1+((word ^ (mask >> 2) ^ (mask >> 3)) & 1), 2)
        return value

    for signing, active in product(range(8), range(2)):
        aggregated, counted = [], []
        for word in range(16):
            error = (word ^ word >> 1 ^ signing) & 7
            # A passive chart with independent biased raw spins.
            passive = F(1, 4)**word.bit_count() * F(3, 4)**(4-word.bit_count())
            reference = F(1, 2)*p**error.bit_count()*(1-p)**(n-error.bit_count()) if active else passive
            direct = F(0)
            for flags in range(8):
                flag_mass = epsilon**flags.bit_count()*(1-epsilon)**(n-flags.bit_count())
                if active and error & ~flags:
                    continue
                conditional = F(1, 2**(1+flags.bit_count())) if active else passive
                marked = sum((not flags & block) << j for j, block in enumerate(blocks))
                correction = sum(relative(mask, word, signing) for mask in allowed if mask & 3 == marked)
                direct += flag_mass * conditional * correction
            posterior = [(F(0) if error & block else ((1-2*p)/(1-p))**block.bit_count())
                         if active else (1-epsilon)**block.bit_count() for block in blocks]
            prefactor = reference * prod(1-u for u in posterior)
            fugacity = [u/(1-u) for u in posterior]
            gas = sum(relative(mask, word, signing) *
                      prod(fugacity[j] for j in bits(mask & 3)) for mask in allowed)
            assert direct == prefactor*gas
            aggregated.append(direct)
            counted.append(prefactor*gas)
            checks += 1
        assert [v/sum(aggregated) for v in aggregated] == [v/sum(counted) for v in counted]
    return checks


class TruncatedVacancy:
    """Weighted trial histories, saved by total nonempty code size."""

    def __init__(self, adjacency, envelope, limit):
        self.adj, self.t, self.limit = adjacency, envelope, limit
        self.degree = max(2, max(mask.bit_count() for mask in adjacency))
        theta = envelope / (1-self.degree**2*envelope)
        self.first_empty = 1/(1+theta)

    def activity(self, component):
        return self.t**component.bit_count() * F(1+(component % 3), 4)

    def zero(self):
        return [F(0)]*(self.limit+1)

    def times(self, left, right):
        return [sum(left[i]*right[j-i] for i in range(j+1)) for j in range(self.limit+1)]

    @cache
    def root(self, host, v):
        a, limit, d = self.first_empty, self.limit, self.degree
        failure = self.zero()
        success = {0: [a]+[F(0)]*limit}
        for m in range(1, limit+1):
            failure[m] = a*d**(2*(m-1))*self.t**m
        for c in parts(host):
            m = c.bit_count()
            if not c >> v & 1 or m > limit or list(components(self.adj, c)) != [c]:
                continue
            mass = a*self.activity(c)
            failure[m] -= mass
            residual, neighbors = host ^ (1 << v), c
            for i in bits(c):
                neighbors |= self.adj[i]
            vacant = [F(1)]+[F(0)]*limit
            for site in bits(neighbors & residual):
                choices = self.root(residual, site)
                occupied = [sum(poly[j] for key, poly in choices.items() if key)
                            for j in range(limit+1)]
                failed_here = self.times(vacant, occupied)
                for j in range(limit-m+1):
                    failure[m+j] += mass*failed_here[j]
                vacant = self.times(vacant, choices[0])
                residual ^= 1 << site
            success[c] = [F(0)]*m+[mass*x for x in vacant[:limit-m+1]]
        assert failure[0] == 0 and min(failure) >= 0
        # Sum zero or more failed trials before the unique final success.
        previous = [F(1)]+[F(0)]*limit
        for j in range(1, limit+1):
            previous[j] = sum(previous[j-i]*failure[i] for i in range(1, j+1))
        return {key: self.times(previous, poly) for key, poly in success.items()}


def history_counts():
    adjacency, full = (2, 5, 2), 7
    comparisons = 0
    for j in (1, 2, 4, 7):
        model = TruncatedVacancy(adjacency, F(1, 4096), j)
        partition = {}
        for host in parts(full):
            partition[host] = sum(prod((model.activity(c) for c in components(adjacency, occupied)),
                                       start=F(1)) for occupied in parts(host))
        residual = full
        approximate = F(1)
        while residual:
            v = bits(residual)[0]
            approximate /= sum(model.root(residual, v)[0])
            residual ^= 1 << v
        assert partition[full] <= approximate <= (1+F(1, 2**j))**6 * partition[full]
        for host in parts(full):
            for v in bits(host):
                probs = model.root(host, v)
                enumerated = {c: sum(series) for c, series in probs.items()}
                direct = {}
                for occ in parts(host):
                    pieces = list(components(adjacency, occ))
                    chosen = next((c for c in pieces if c >> v & 1), 0)
                    mass = prod((model.activity(c) for c in pieces), start=F(1))
                    direct[chosen] = direct.get(chosen, F(0))+mass/partition[host]
                for c, exact in direct.items():
                    assert 0 <= exact-enumerated.get(c, F(0)) <= (1+20*model.t)/2**j
                    comparisons += 1
                assert 0 <= 1-sum(enumerated.values()) <= (1+20*model.t)/2**j
    return comparisons


def capped_atoms():
    n, p = 5, F(1, 3)
    k, epsilon = 2, 2*p
    posterior = p/(1-p)
    prior_over = sum(comb(n, j)*epsilon**j*(1-epsilon)**(n-j) for j in range(k))
    worst = sum(comb(n, j)*posterior**j*(1-posterior)**(n-j) for j in range(k))
    comparisons = 0
    for signing in range(1 << n):
        total = moment = F(0)
        for x in range(1 << (n+1)):
            errors = (x ^ x >> 1 ^ signing) & ((1 << n)-1)
            d = errors.bit_count()
            target = p**d*(1-p)**(n-d)/2
            good = F(0)
            for flags in range(1 << n):
                f = flags.bit_count()
                if errors & ~flags or f < k:
                    continue
                good += epsilon**f*(1-epsilon)**(n-f)/2**(1+f)
            missing = sum(comb(n-d, j)*posterior**j*(1-posterior)**(n-d-j)
                          for j in range(max(0, k-d)))
            assert good == target*(1-missing) and missing <= worst
            atom, surrogate = (good+(1+prior_over)*(x == 0))/2, (target+(x == 0))/2
            assert (1-worst)*surrogate <= atom <= (1+worst)*surrogate
            total += atom
            moment += target**2/atom
            comparisons += 1
        assert total == 1 and moment <= 2/(1-worst)
    return comparisons, prior_over, worst


if __name__ == "__main__":
    print("Pinned component-weight path atoms:", pinned_charts())
    print("Truncated vacancy probabilities:", history_counts())
    count, overall, rare = capped_atoms()
    print("Capped source atoms:", count, "overflow mass:", overall, "largest conditional overflow:", rare)
