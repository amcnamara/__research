# Ten-site calibration at the signed parallel SAT passage threshold

On the received eleven-pivot SAT files, a sampler can preserve the actual free parity and put independent fair bits on **every nine-site window** of each free group while passing with probability greater than two thirds. Preserving every ten-site marginal of the first group already puts two-thirds passage out of reach, even if the sampler has arbitrary information about all second-group bits and all printed signs. Ten is the least such order for each first parity. [Verified exact certificates](../experiments/parallel_sat_site_window_certificates.json) · [Received-word sampler](../experiments/local_window_prices_for_parallel_sat_parity_words.py)

| Vulnerable first parity | Best nine-wise passage | Best ten-wise passage | Best passage with whole first marginal uniform |
|---|---:|---:|---:|
| Even | 452892830996833/669933231931392 $`\approx 0.676027`$ | 40002504069595203/61898721186283520 $`\approx 0.646257`$ | 0.506655 |
| Odd | 9732063671639/14516496220160 $`\approx 0.670414`$ | 125502620429/202978099200 $`\approx 0.618306`$ | 0.523453 |

The promise concerns the law of the final first-group bits conditional on the received file, the pinned contents and the requested parity. Distinct windows within each free group have the specified laws. A signed bijection creates correlations between the two different groups. Conditioning the output again on a successful native check changes its law. Previous direct and derandomized word readers attain literal loss zero with the original pins and parities. [Single-cell and coordinated full-marginal comparison](passage-probabilities-for-correlated-uniform-parity-sat-words.md)

## Reduction to two bank counts

Let $i,j$ count vulnerable first sites in the two signed banks. After individual site sign changes the uniform-window promise is the usual uniformity of all bit vectors on any set of at most $k$ sites. Every physical word at this first exterior loses at least $`5\min(i,j)`$ original clauses on this input. One input-derived signed bijection to the partner group attains equality simultaneously on every first word and preserves the requested second parity. The strict cutoff $495/16$ therefore gives the Boolean objective $`f(i,j)=1_{\min(i,j)\le6}`$. The whole cost bound and the attaining case are checked for natural-number partitions in Lean. [Four-sign proof](uniform-parity-marginals-on-satisfiable-parallel-sat-stars.md) · [Lean bank partition](../lean/ParallelBankSignCosts.lean)

Permuting sites independently within each bank and exchanging the two banks preserves both the promise and the objective. Symmetrization therefore reduces the optimum exactly to a law on $`0\le i\le j\le15`$ with $`i+j\equiv p\pmod 2`$. There are 72 such pairs at even parity and 64 at odd parity. Each law lifts to named words by randomly ordering the bank counts and sampling uniform subsets of those sizes. Signing and permuting the actual sites on the partner side preserves its own $k$-site marginals.

For $a$ designated sites of a bank containing $i$ vulnerable sites, their product character has expectation $`K_a(i)/{15\choose a}`$, where
```math
 K_a(i)=\sum_h(-1)^h{i\choose h}{15-i\choose a-h}.
```
For $`a\le b`$, combine the two possible bank orders to get
```math
 M_{ab}(i,j)=
 \frac{K_a(i)K_b(j)+K_a(j)K_b(i)}{2{15\choose a}{15\choose b}}.
```
Every named window through order $k$ is uniform exactly when the constant moment is one and the expectations of $`M_{ab}`$ vanish for $`1\le a+b\le k`$ in this symmetrized law. Fourier inversion on each Boolean window gives the implication back to all local probabilities. The fixed parity is imposed on the support itself. The dual relationship between $k$-wise Boolean laws and pointwise polynomial majorants is the finite linear-programming duality described by Benjamini, Gurel-Gurevich and Peled. The two-bank quotient and its displayed SAT threshold specify the calculation here. [Benjamini, Gurel-Gurevich and Peled, §3.1](https://arxiv.org/abs/1201.3261)

## Exact optimality and physical words

For each of the four rows of the certificate file, the primal is a nonnegative rational law satisfying every displayed moment. The dual is a rational polynomial $`\sum c_{ab}M_{ab}\ge f`$ on **every** parity-allowed count pair. Its constant coefficient equals the primal passing probability. Checking these facts with integer arithmetic proves optimality independently of the solver used to find the coefficients. Only 30 unordered count pairs need positive mass at order nine, and 36 at order ten. The ten-wise impossibility and the nine-wise construction imply minimality by inclusion of window families. [Exact primal and dual verifier](../experiments/local_window_prices_for_parallel_sat_parity_words.py)

There is also a stable exact-parity obstruction. Suppose every ten-site marginal of the first group is within total variation $`\epsilon`$ of uniform. Each nonconstant character through order ten then has expectation in $`[-2\epsilon,2\epsilon]`$, including after symmetrization. Thus the upper bound increases by at most $`2\epsilon\sum_{(a,b)\ne(0,0)}|c_{ab}|`$. The rational sums including the factor two are less than 3,897 at even parity and 9,837 at odd parity. Taking $`\epsilon\le1/250000`$ keeps both upper bounds strictly below two thirds.

The numbered entry receives just the clauses, measurement addresses, center count and incoming word. It validates the signed four-pattern structure, reads the actual parity and bank pairing, verifies the archived certificate, samples its rational masses and restores every private name. The independent checker computes the probability of every specified local bit pattern from the two hypergeometric laws, testing all 3,432 symmetry classes through the respective window orders. It also damages each dual to verify rejection. On the two P11 files with 6,270 and 8,250 clauses, it filled both attainable bank orderings of every positive count atom at all four prescribed parity pairs, plus ordinary draws from the public sampler. All 1,028 full-word checks gave exactly $`5\min(i,j)`$, preserved every pin and measured parity, and recovered the certified probabilities. [Literal and marginal checks](../experiments/check_local_window_passage_on_numbered_sat_stars.py)

This threshold tests an explicit weaker marginal promise on the structural cell. A general SAT reduction to that cell, the full all-input acquisition problem, and both project objectives remain open.
