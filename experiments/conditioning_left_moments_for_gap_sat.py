"""Exact controls for left-only prefix, pivot and direction tests."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def sign(x):
    return 1 if x >= 0 else -1


def mean(xs):
    values = list(xs)
    return F(sum(values), len(values))


def public_sdp(blocks, a):
    # The right graph is a star: its distinct edge signs can be set independently.
    coefficients = {}
    for i, h, s in blocks:
        coefficients[h] = coefficients.get(h, 0) + s*a[i]
    return F(sum(abs(v) for v in coefficients.values()), len(blocks))


def error(blocks, word):
    left, right = word
    return mean(s*left[i]*right[0]*right[h] != 1 for i,h,s in blocks)


def mixed_controls():
    rng = Random(3563)
    prefixes = pivots = directions = 0
    for trial in range(40):
        n_left, n_right = 4, 4
        words = [([rng.choice((-1,1)) for _ in range(n_left)],
                  [rng.choice((-1,1)) for _ in range(n_right)]) for _ in range(4)]
        blocks = [(i, rng.randrange(1,n_right), rng.choice((-1,1))) for i in range(n_left)]
        blocks += [(rng.randrange(n_left), rng.randrange(1,n_right), rng.choice((-1,1)))
                   for _ in range(12)]
        delta = mean(error(blocks, w) for w in words)
        probs = [mean(i == j for i,_,_ in blocks) for j in range(n_left)]
        for size in range(3):
            for ids in combinations(range(n_left), size):
                for values in product((-1,1), repeat=size):
                    matches = [w for w in words if all(w[0][i] == s for i,s in zip(ids, values))]
                    if not matches:
                        continue
                    mu = [mean(w[0][i] for w in matches) for i in range(n_left)]
                    d = mean(error(blocks, w) for w in matches)
                    for a in product((-1,1), repeat=n_left):
                        conditional_gram = mean(s*a[i]*w[1][0]*w[1][h] for i,h,s in blocks for w in matches)
                        signed_mean = sum(p*v*bit for p,v,bit in zip(probs, mu, a))
                        assert public_sdp(blocks, a) >= conditional_gram >= signed_mean-2*d
                        prefixes += 1
        for l in range(n_left):
            cov = [mean(w[0][i]*w[0][l] for w in words) for i in range(n_left)]
            a = list(map(sign, cov))
            assert public_sdp(blocks, a) >= sum(p*abs(v) for p,v in zip(probs,cov)) - 2*delta
            pivots += 1
        signals, errors, scores = [], [], []
        for g in product((-1,1), repeat=4):
            corr = [mean(t*w[0][i] for t,w in zip(g, words)) for i in range(n_left)]
            a = list(map(sign, corr))
            signal = sum(p*abs(v) for p,v in zip(probs,corr))
            residual = mean(abs(mean(t*(w[0][i]-s*w[1][0]*w[1][h]) for t,w in zip(g,words)))
                            for i,h,s in blocks)
            # The exact feasible bilinear Gram has left vectors (t*right_j)/2 and right vectors right_h/2.
            feasible = mean(s*a[i]*t*w[1][0]*w[1][h] for i,h,s in blocks for t,w in zip(g,words))
            assert public_sdp(blocks, a) >= feasible >= signal-residual
            signals.append(signal)
            errors.append(residual)
            scores.append(public_sdp(blocks, a))
            directions += 1
        assert 12*mean(signals)**2 >= 1 and mean(errors)**2 <= delta  # r=4 and T_r=1.
        assert max(scores) >= mean(signals) - mean(errors)
    return prefixes, pivots, directions


def tree_control():
    # Each independent latent spin controls an opposite pair of left signs.
    # A private right leaf reads this latent spin, so all preferred parities hold exactly.
    groups, depth = 64, 4
    blocks = [(2*i, i+1, 1) for i in range(groups)] + [(2*i+1, i+1, -1) for i in range(groups)]
    alpha = F(1,1024)
    threshold = 73*alpha
    p0 = F(3,8)**depth
    e = F(1,128)
    assert (1-74*alpha-2*F(1,16))/2-2*e > F(3,8)
    visited = leaves = 0
    pending = [{}]
    while pending:
        fixed = pending.pop()
        mass = F(1, 2**len(fixed))
        bias = [fixed.get(i//2, 0) * (1 if i % 2 == 0 else -1) for i in range(2*groups)]
        # A common small upward perturbation breaks all unbiased-coordinate ties consistently.
        phat = mass + p0*e/16
        estimates = [min(1,max(0,(mass*(1+x)/2 + p0*e/16)/phat)) for x in bias]
        assert all(abs(v-(1+x)/2) <= e for v,x in zip(estimates,bias)) and phat >= p0/2
        a = [sign(v-F(1,2)) for v in estimates]
        assert public_sdp(blocks, a) == F(len(fixed),groups) < threshold
        visited += 1
        if len(fixed) == depth:
            leaves += 1
            assert mass == F(1,2**depth) and mass >= p0
            continue
        i = max((i for i in range(2*groups) if i//2 not in fixed), key=lambda i: min(estimates[i],1-estimates[i]))
        assert bias[i] == 0
        for bit in (-1,1):
            pending.append(fixed | {i//2: bit})
    assert leaves == 2**depth
    return visited, leaves


if __name__ == '__main__':
    p, s, d = mixed_controls()
    print(f'{p} exact conditional-Gram comparisons, {s} pivot scores, {d} direction scores')
    nodes, leaves = tree_control()
    print(f'{nodes} rejected nodes, {leaves} positive leaves in the depth-four zero-error tree')
