"""Adaptive shared choices, information usage, and parent-conditioned spin transfers."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import fsum, log, log2, prod

from interior_selector_marginal import bridge, mul, private, trace_chain
from partitioned_xor_writes import literal_block_transfers


BITS = (0, 1)
WORDS = tuple(product(BITS, repeat=3))
DEPTH = 3
PARENT = (F(2, 5), F(3, 5))
DISTANCE = F(1, 20)


def good(parent, past):
    return not past or (parent+sum(past[-1])) % 2 == 0


@lru_cache(None)
def target(parent, past):
    if good(parent, past):
        p = F(1, 16)
        return tuple(sum(prod(p if x != phase else 1-p for x in word)
                         for phase in BITS)/2 for word in WORDS)
    p = F(1+parent, 3)
    return tuple(prod(p if x else 1-p for x in word) for word in WORDS)


def kl_bits(left, right):
    return fsum(float(p)*log2(p/q) for p, q in zip(left, right) if p)


@lru_cache(None)
def split_law(law, site):
    single = [sum(p for w, p in zip(WORDS, law) if w[site] == b) for b in BITS]
    rest = {}
    for w, p in zip(WORDS, law):
        key = w[:site]+w[site+1:]
        rest[key] = rest.get(key, 0)+p
    return tuple(single[w[site]]*rest[w[:site]+w[site+1:]] for w in WORDS)


@lru_cache(None)
def options(parent, past, flag, last_label, default):
    law = target(parent, past)
    site = (parent+last_label+sum(map(sum, past))) % 3
    if not flag:
        if default == "atom":
            kernel = (F(1),)+(F(0),)*7
        else:
            independent = split_law(law, site)
            kernel = independent if default == "split" else tuple((p+q)/2 for p, q in zip(law, independent))
        return [(0, F(1), kernel, site)]
    # The label also carries a redundant fair bit on some histories.
    extras = BITS if (parent+last_label+len(past)) % 2 == 0 else (0,)
    records = []
    for b in BITS:
        marginal = sum(p for w, p in zip(WORDS, law) if w[site] == b)
        kernel = tuple(p/marginal if w[site] == b else F(0) for w, p in zip(WORDS, law))
        for extra in extras:
            records.append((2*b+extra, marginal/len(extras), kernel, site))
    return records


def adaptive_control(rare, default):
    # Each path carries its joint probability and the product of its label probabilities.
    traces = {(h, (), (flag,)): (PARENT[h]*p, p)
              for h in BITS for flag, p in enumerate((1-rare, rare)) if p}
    target_prefix = {(h, ()): p for h, p in enumerate(PARENT)}
    info = residual = forward = 0.0
    expected_good = close_p = close_q = F(0)
    prefixes = 0
    for _ in range(DEPTH):
        next_traces = {}
        next_target = {}
        public = defaultdict(lambda: [F(0)]*8)
        edges = []
        for (h, past, labels), (joint, label_product) in traces.items():
            choices = options(h, past, labels[0], labels[-1], default)
            assert sum(a for _, a, _, _ in choices) == 1
            for label, a, kernel, site in choices:
                assert sum(kernel) == 1
                if default != "soft" or labels[0]:
                    assert split_law(kernel, site) == kernel
                edges.append((h, past, joint*a, kernel, site))
                for i, (w, prob) in enumerate(zip(WORDS, kernel)):
                    if prob:
                        mass = joint*a*prob
                        next_traces[h, past+(w,), labels+(label,)] = (mass, label_product*a)
                        public[h, past][i] += mass
        marginals = {}
        for (h, past), values in public.items():
            prefixes += 1
            q_prefix = sum(values)
            q = tuple(v/q_prefix for v in values)
            marginals[h, past] = q
            p, p_prefix = target(h, past), target_prefix[h, past]
            forward += float(p_prefix)*kl_bits(p, q)
            if good(h, past):
                expected_good += p_prefix
                for i in (0, 1):
                    table = [sum(v for w, v in zip(WORDS, p) if w[i:i+2] == pair)
                             for pair in product(BITS, repeat=2)]
                    assert table[0]*table[3]-table[1]*table[2] >= 3*DISTANCE
                if sum(abs(x-y) for x, y in zip(p, q)) <= DISTANCE:
                    close_p += p_prefix
                    close_q += q_prefix
            for w, weight in zip(WORDS, p):
                next_target[h, past+(w,)] = p_prefix*weight
        info += fsum(float(mass)*kl_bits(kernel, marginals[h, past])
                     for h, past, mass, kernel, _ in edges)
        residual += fsum(float(mass)*kl_bits(kernel, split_law(kernel, site))
                         for _, _, mass, kernel, site in edges)
        traces, target_prefix = next_traces, next_target

    out = defaultdict(F)
    for (h, w, _), (mass, _) in traces.items():
        out[h, w] += mass
    assert sum(out.values()) == sum(target_prefix.values()) == 1
    cash = fsum(-float(mass)*log2(a) for mass, a in traces.values())
    hidden = fsum(-float(mass)*log2(mass/out[h, w]) for (h, w, _), (mass, _) in traces.items())
    assert abs(cash-info-hidden) < 1e-10
    moment = sum(p*p/out[h, w] for (h, w), p in target_prefix.items())
    full_kl = fsum(float(p)*log2(p/out[h, w]) for (h, w), p in target_prefix.items())
    assert abs(full_kl-forward) < 1e-10 and full_kl <= log2(moment)+1e-10
    assert DEPTH*close_q*moment >= close_p**2
    coeff = float(DISTANCE)**2/(2*log(2))
    assert info+residual+1e-10 >= coeff*float(close_q)/(2 if default == "soft" else 1)
    lower_mass = max(float(expected_good)-2*log(moment)/float(DISTANCE)**2, 0)
    assert float(close_p)+1e-10 >= lower_mass
    if rare == 1:
        assert moment == 1 and close_p == expected_good and cash > info > 0
    return len(traces), prefixes, cash, info, residual


def physical_control(spacer):
    blocks = {p: literal_block_transfers(spacer, p) for p in product(BITS, repeat=2)}
    probe = mul(private(1, probe=True), bridge(spacer, demand=1))
    checked = cuts = completions = 0
    for h in product(BITS, repeat=3):
        left, right = blocks[h[:2]], blocks[h[1:]]
        joint = {(w, v): trace_chain([left[w], right[v], probe]) for w, v in product(WORDS, repeat=2)}
        row_sums = {w: sum(joint[w, v] for v in WORDS) for w in WORDS}
        for prefix in (None, *WORDS):
            table = row_sums if prefix is None else {w: joint[prefix, w] for w in WORDS}
            total = sum(table.values())
            for i in (0, 1):
                edge = [sum(n for w, n in table.items() if w[i:i+2] == pair)
                        for pair in product(BITS, repeat=2)]
                assert edge[0]*edge[3] > edge[1]*edge[2]
                cuts += 1
            for i in range(3):
                rest = {w[:i]+w[i+1:]: 0 for w in WORDS}
                singles = [0, 0]
                for w, n in table.items():
                    rest[w[:i]+w[i+1:]] += n
                    singles[w[i]] += n
                for w, n in table.items():
                    pair = w[:i]+w[i+1:]
                    # The fair singleton × true pair gives D≤2. Sampling the
                    # singleton label then its conditional pair is exact.
                    assert n <= rest[pair]
                    assert F(singles[w[i]], total)*F(n, singles[w[i]]) == F(n, total)
                    checked += 1
                assert sum(rest.values()) == total == sum(singles)
        # Check a rare exact branch on the joint two-block word. The default is
        # an atom; exact completion can then be used on either branch.
        total = sum(row_sums.values())
        for m in (1, 2, 4, 17):
            default = (WORDS[sum(h)], WORDS[0])
            for atom, weight in joint.items():
                numerator = weight+(m-1)*total*(atom == default)
                assert numerator >= weight
                if m > 1 and atom != default:
                    assert numerator == weight
                completions += 1
    return checked, cuts, completions


if __name__ == "__main__":
    traces = histories = 0
    for prob, default in ((F(1), "atom"), (F(1, 2), "atom"), (F(1, 8), "split"),
                          (F(1, 4), "soft"), (F(0), "soft")):
        n, p, cash, info, residual = adaptive_control(prob, default)
        traces += n
        histories += p
        print(f"Exact branch {prob}, default {default}: label entropy {cash:.7f}, "
              f"revealed information {info:.7f}, residual dependence {residual:.7f} bits.")
    print(f"Verified {traces:,} adaptive traces and {histories:,} public prefixes.")
    atoms, cuts, completions = physical_control(1)
    print(f"Checked {atoms:,} literal singleton-label identities, {cuts} conditional positive edges "
          f"and {completions:,} full-word dominance comparisons.")
