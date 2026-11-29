"""Check private lookup tables, separated cubic monomials and correlated inputs exactly."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_integer_prefix_forecasts_and_cold_tag_correction import row_word
from check_two_input_boolean_laws_on_the_retained_sat_rows import product_table
from overlapping_matching_error_patches import dependencies, indices


def coefficients(values):
    """Boolean Möbius inversion on an explicitly enumerated table."""
    result = list(values)
    for j in range((len(result)-1).bit_length()):
        for mask in range(len(result)):
            if mask >> j & 1:
                result[mask] ^= result[mask ^ (1<<j)]
    return {i for i,b in enumerate(result) if b}


def private_lookup_tests():
    counts = maximal = 0
    for a,b in ((0,1),(1,0),(0,0)):
        total = 6
        values = [x >> (2 + 2*(x>>a&1) + (x>>b&1)) & 1 for x in range(1<<total)]
        for pins in product((-1,0,1),repeat=total):
            live = [i for i,v in enumerate(pins) if v == -1]
            base = sum(int(v==1)<<j for j,v in enumerate(pins))
            local = [values[base | sum(((w>>j)&1)<<site for j,site in enumerate(live))]
                     for w in range(1<<len(live))]
            terms = coefficients(local)
            assert all(term.bit_count() <= 3 for term in terms)
            private = any(any(live[j]>=2 for j in indices(term)) for term in terms)
            if not private:
                assert all(term.bit_count() <= 2 for term in terms)
            else:
                assert any(any(live[j]>=2 for j in indices(term)) for term in terms if term)
            top = [term for term in terms if term and not any(term!=other and term&other==term for other in terms)]
            assert 7*len(top) >= len(terms-{0})
            for term in top:
                # Conditioning every exterior bit cannot erase an inclusion-maximal coefficient.
                away = [i for i in range(len(live)) if not term>>i&1]
                included = tuple(indices(term))
                for assignment in range(1<<len(away)):
                    boundary = sum(((assignment>>j)&1)<<i for j,i in enumerate(away))
                    table = [local[boundary | sum(((m>>j)&1)<<i for j,i in enumerate(included))]
                             for m in range(1<<len(included))]
                    assert sum(table)%2
                    assert max(table) == 1 and min(table) == 0
                    maximal += 1
            counts += 1
    return counts, maximal


def joint_channels(rng):
    # One arbitrary private uniform per row, equivalently four independently stored address bits.
    shared = (F(1,3), F(3,7), F(4,5))
    shared_mass = product_table(shared)
    scopes = ((0,1),(1,2))
    cases = conditional = 0
    for _ in range(15):
        parameters = [tuple(rng.choice((F(0),F(2,7),F(1,2),F(1))) for _ in range(4))
                      for _ in scopes]
        expected = Counter()
        for x,px in enumerate(shared_mass):
            observed = [p[2*(x>>a&1)+(x>>b&1)] for (a,b),p in zip(scopes,parameters)]
            for word,v in enumerate(product_table(observed)):
                expected[word] += px*v
        simulated = Counter()
        tables = product_table(parameters[0]+parameters[1])
        for table,pt in enumerate(tables):
            if not pt:
                continue
            for x,px in enumerate(shared_mass):
                word = sum(((table>>(4*j+2*(x>>a&1)+(x>>b&1)))&1)<<j
                           for j,(a,b) in enumerate(scopes))
                simulated[word] += px*pt
                conditional += 1
        assert expected == simulated
        cases += len(expected)
    return cases, conditional


def separated_characters(rng):
    # Direct independent check of the cubic packing bound on small site lists.
    checked = trials = 0
    n = 7
    weights = product_table((F(1,3), F(2,3), F(1,2), F(3,5), F(4,5), F(1,4), F(1,2)))
    s = F(1, 5)
    candidates = [i for i in range(1,1<<n) if i.bit_count() <= 3]
    for _ in range(360):
        terms = rng.sample(candidates,rng.randrange(1,19))
        maximal = [v for v in terms if not any(v!=t and v&t==v for t in terms)]
        chosen, forbidden = [], 0
        for v in maximal:
            if v&forbidden:
                continue
            chosen.append(v)
            forbidden |= v
            for term in terms:
                if v&term:
                    forbidden |= term
        assert len(terms)<=7*len(maximal)
        assert all(sum(bool(term&v) for v in chosen)<=1 for term in terms)
        signs = [(-1)**sum((x & term)==term for term in terms) for x in range(1<<n)]
        assert abs(sum(p*b for p,b in zip(weights,signs))) <= (1-2*s**3)**len(chosen)
        checked += len(chosen)
        trials += 1
    return trials, checked


def joint_seed_controls():
    # Test the rare-word upper without a supplied common seed, and the seeded realization.
    rows = (1,2,3,4,5,6,7)
    words = [row_word(rows, x) for x in range(8)]
    checks = dependencies(rows)
    cases = checked = 0
    for weight,h,budget in product((F(1),F(1,3),F(1,256)), (0,5), (1,3,32,513)):
        target = Counter({y^h:weight**((y^h).bit_count()) for y in words})
        norm = sum(target.values())
        p = [target[y]/norm for y in range(128)]
        q = [(1-F(1,budget))/128 + v/budget for v in p]
        assert sum(v*v/t for v,t in zip(p,q) if v) <= budget
        # Enumerate the product reference on shared bits with Q's genuine one-site marginals.
        marginals = [sum(v for y,v in enumerate(q) if y>>j&1) for j in range(7)]
        ref = product_table(marginals)
        assert sum(ref)==1
        event = [i for i,(a,b) in enumerate(zip(p,ref)) if a >= b]
        assert sum(p[i] for i in event)-sum(ref[i] for i in event) == sum(abs(a-b) for a,b in zip(p,ref))/2
        for check in checks:
            assert all(not ((v^h)&check).bit_count()%2 for v in target)
        cases += 1
        checked += len(p)
    return cases, checked


if __name__ == "__main__":
    print("Pinned private tables and maximal-term restrictions",private_lookup_tests(),flush=True)
    print("Conditional output atoms and private-table draws",joint_channels(Random(92117)),flush=True)
    print("Cubic characters and separated terms",separated_characters(Random(80911)),flush=True)
    print("Correlated, seeded and product-reference controls",joint_seed_controls(),flush=True)
