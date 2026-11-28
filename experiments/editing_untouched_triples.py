"""Exact finite controls for editing the silent triples of a positive cycle."""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def gain_slots(mask, n):
    """Count gains of sizes one, two and three, cutting at a nonsilent site."""
    full = (1 << n)-1
    if mask == full:
        lengths = [n]  # the cyclic run has n clause starts
    else:
        off = full ^ mask
        cut = (off & -off).bit_length()-1
        lengths = []
        run = 0
        for offset in range(1, n+1):
            if mask >> ((cut+offset) % n) & 1:
                run += 1
            else:
                lengths.append(max(0, run-2))
                run = 0
    return (sum(v % 3 == 1 for v in lengths), sum(v % 3 == 2 for v in lengths),
            sum(v//3 for v in lengths))


def slot_loss(slots, budget):
    a, b, c = slots
    starts = a+2*b+3*c
    return max(0, a+b+c-budget, starts-c-2*budget, starts-3*budget)


def edit_table(n):
    """Direct DP over the first edited bit, independent of the run decomposition."""
    triples = [sum(1 << ((i+j) % n) for j in range(3)) for i in range(n)]
    table = [[sum(mask & triple == triple for triple in triples)]
             for mask in range(1 << n)]
    for k in range(1, n+1):
        for mask, row in enumerate(table):
            next_losses = (table[mask ^ (1 << j)][k-1] for j in range(n) if mask >> j & 1)
            row.append(min(next_losses, default=0))
    return table


def exhaustive_profiles(n):
    table = edit_table(n)
    slots = [gain_slots(mask, n) for mask in range(1 << n)]
    profiles = differences = neighbors = 0
    for mask, (row, gains) in enumerate(zip(table, slots)):
        clear = sum(gains)
        assert row[clear] == 0 and (clear == 0 or row[clear-1] > 0)
        for k, loss in enumerate(row):
            assert loss == slot_loss(gains, k)
            profiles += 1
        for i in range(n):
            if mask >> i & 1:
                continue
            larger = mask | (1 << i)
            assert all(abs(a-b) <= 2 for a, b in zip(gains, slots[larger]))
            assert 0 <= sum(slots[larger])-clear <= 1
            for a, b in zip(row, table[larger]):
                assert 0 <= b-a <= 3
                differences += 1
            neighbors += 1
    return table, slots, profiles, differences, neighbors


def finite_means(n, slots):
    for u in (F(0), F(1, 7), F(1, 2), F(4, 5), F(1)):
        a, q = u.numerator, u.denominator
        totals = [0, 0, 0]
        for mask, gains in enumerate(slots):
            mass = a**mask.bit_count() * (q-a)**(n-mask.bit_count())
            for j, gain in enumerate(gains):
                totals[j] += mass*gain
        computed = [F(value, q**n) for value in totals]
        predicted = [F(0)]*3
        for size in range(3, n+1):
            if size < n-1:
                runs = n*(1-u)**2*u**size
            elif size == n-1:
                runs = n*(1-u)*u**size  # the two ends share the sole nonsilent site
            else:
                runs = u**n
            starts = size if size == n else size-2
            for j, count in enumerate((starts % 3 == 1, starts % 3 == 2, starts//3)):
                predicted[j] += runs*count
        assert predicted == computed
        assert sum((j+1)*v for j, v in enumerate(computed)) == n*u**3
        # A linear run of size l costs floor(l/3) edits to clear.
        clear = n*(1-u)*sum(u**k for k in range(3, n, 3)) + u**n*((n+2)//3)
        assert clear == sum(computed)
        denom = 1+u+u*u
        c1, c2, c3 = (1-u)*u**3/denom, (1-u)*u**4/denom, u**5/denom
        assert c1+c2+c3 == u**3/denom and c1+2*c2+3*c3 == u**3
    return 5*3  # one comparison per slot and parameter


def selected_words(n, table):
    """Pool a trajectory and its time-reversed update list, retaining every visited word."""
    full = (1 << n)-1
    costs = {}
    for path in product(range(2*(n+1)), repeat=3):
        silent, word = full, 0
        visited = [word]
        for code in path:
            site, value = divmod(code, 2)
            if site < n:
                b = 1 << site
                silent &= ~b
                word = (word | b) if value else (word & ~b)
            visited.append(word)
        best = min(table[full ^ x][1] for x in visited)
        frozen = table[silent][1]
        assert best >= frozen
        costs[path] = best, frozen
    successes = certified_candidates = 0
    for path, (best, frozen) in costs.items():
        other, certificate = costs[path[::-1]]
        successes += min(best, other) == 0
        certified_candidates += min(frozen, certificate) == 0
    possible = sum(frozen == 0 for _, frozen in costs.values())
    assert 0 < successes <= certified_candidates <= 2*possible
    assert possible < len(costs)
    return len(costs)


def block_lower(b, u):
    r = b-2
    return r-(r-1)*u-(r-2)*u**2-comb(r-2, 2)*u**3


def block_hit(b, u):
    """Exact chance of three successive silent sites in a noncyclic block."""
    a, q = u.numerator, u.denominator
    ends = (1, 0, 0)
    for _ in range(b):
        ends = (sum(ends)*(q-a), ends[0]*a, ends[1]*a)
    return 1-F(sum(ends), q**b)


def endpoint():
    tests = 0
    for b in range(5, 11):
        for u in (F(1, 17), F(1, 3), F(1, 2)):
            forced = [7 << i for i in range(b-2)]
            a, q = u.numerator, u.denominator
            good = sum(a**m.bit_count()*(q-a)**(b-m.bit_count())
                       for m in range(1 << b) if any(m & g == g for g in forced))
            prob = block_hit(b, u)
            assert prob == F(good, q**b) and prob >= u**3*block_lower(b, u)
            tests += 1
    b, u = 1024, F(1, 1 << 20)
    assert block_hit(b, u) > u**3*block_lower(b, u)
    # For n >= 1024 b the floor loses at most 1/1024 of the available blocks.
    # The normalized Bonferroni lower bound decreases in u, so the endpoint suffices.
    mean_floor = F(128, b)*F(1023, 1024)*block_lower(b, u)
    assert mean_floor > F(255, 2)
    coarse_bound = b - 2 - comb(b-2, 2)*u
    assert F(128, b)*F(1023, 1024)*coarse_bound > F(255, 2)
    assert (F(255, 2)-127)**2/(2*F(255, 2)) == F(1, 1020) > F(1, 1024)
    ln2_lower = 2*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(4))
    assert 29*ln2_lower > F(201, 10)
    assert (127-63, 127-98) == (64, 29)
    # At integer mean k, pair the lower Poisson half with upper masses about k-1/2.
    # A larger mean only increases the probability of at least k rings.
    poisson = 0
    for k in range(1, 65):
        for j in range(k):
            assert k**(2*j+1)*factorial(k-1-j) >= factorial(k+j)
            poisson += 1
    return tests+1, poisson


if __name__ == "__main__":
    profiles = differences = neighbors = means = pooled = 0
    for n in range(3, 13):
        table, slots, p, d, edges = exhaustive_profiles(n)
        profiles += p
        differences += d
        neighbors += edges
        means += finite_means(n, slots)
        if n in (6, 7):
            pooled += selected_words(n, table)
    blocks, poisson = endpoint()
    print(f"{profiles:,} exact cyclic mask/budget optima and {differences:,} loss sensitivity checks "
          f"on {neighbors:,} one-site changes.")
    print(f"{means} finite slot means and {pooled:,} paired scan histories with "
          f"adaptive time and one-edit selection.")
    print(f"{blocks} block lower bounds and {poisson:,} Poisson mass pairs; certified 63 and 98 "
          "edits per lambda*n at exponent lambda*n/1024.")
