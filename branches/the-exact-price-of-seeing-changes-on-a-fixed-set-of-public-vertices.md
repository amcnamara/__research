# The exact price of seeing changes on a fixed set of public vertices

December 16, 2026. Family 947, BIAS, r1871.

Fix the distance on the diagonal, and allow the chooser to read every proper signed ternary before returning its parity and correction. The number of individual table arguments and the number of latent vertices they involve are different resources. There is an exact finite price for the latter in the protected law. **Every sign pattern that attains this bound can be implemented using ordinary diagonal names and their public change literals.** No chosen word is provided to the reader. We also transfer the bound to the actual two-word search question, with the inverse polynomial gap specified below.

## One block, fixed total

Use the [full grammar and signed choices](when-two-positions-beat-ordinary-parity-at-the-full-public-distance.md), with $`m=2^k`$ initial names, $`d=2^{\lceil\log_2 k^2\rceil}`$ latent positions, the full address and all $`r=2k`$ steps enabled. Fix a polynomial-time computable power of two $N$ with $`r\le N\le d`$. In particular one can take $`N=d`$ with **no block restriction whatsoever**. Use one aligned block of $N$ indices. As before the sums of the high share polynomials prescribe its block prefix. Each permitted true instance has a unique old assignment, two distinct nonzero latent endpoints and **exactly** $r$ changed diagonal positions. The print can be arbitrarily signed and relabeled.

The ordinary parity can read all positions. Only for the nonlinear table, count distinct active block vertices used by its arguments in the [protected comparison](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#a-shorter-pair-pays-for-every-local-observation). In this accounting an array cell uses its endpoints, a diagonal change uses its one vertex, a gate comparing cells uses at most four vertices, and a copy retains its source's assignment. Include any vertex at which an equality indicator or its final share summation is observed, as well as the vertices of any inspected latent values or intermediate computations supplying them. Internal protected products still incur their share inspections. The ordinary support is unrestricted. Fix the number $h$ of allowed individual table arguments. The vertex budget is always at most $`4h`$. A smaller budget $q$ means that at most $q$ block vertices in total are involved. This additional condition concerns the output. The reader receives no chart.

Write the unnormalized binary character sums and the coefficients for a specified hit pattern as
```math
 \begin{aligned}
 K_j^n(w)&=[t^j](1-t)^w(1+t)^{n-w},\\[0pt]
 C_j(w)&=\frac{K_{r-j}^{N-q}(w)}{\binom Nr},\\[0pt]
 F_q(w)&=C_0(w)-\sum_{j=1}^{q}\binom qj|C_j(w)|,\qquad
 \mu_q=-\min_{0\le w\le N-q}F_q(w).
 \end{aligned}
```
Impossible indices have coefficient zero. Use $`0\le q\le N`$. The normalization is such that a mean sign product $`-\mu_q`$ gives success $`(1+\mu_q)/2`$.

* With at most $q$ touched block vertices, this success is attainable up to a sampling loss $`2^{-n_{\mathrm{pub}}}`$ on **every actual promised input**, where $`n_{\mathrm{pub}}`$ is the arity. It uses at most $`\max(0,2q-2)`$ physical table arguments.
* In the ideal comparison where the $r$ changed vertices are uniformly distributed, the bound is exact for fixed local observations with the independence specified below. On a chosen growing print the same upper bound, up to $`2^{-\Omega(d)}`$, applies to simultaneous guarantees on the legal formal candidates. This is after inspecting every clause.
* If a polynomial-time uniform reader with these two fixed budgets exceeds this threshold by $`m^{-c}`$ for any fixed $`c\gt0`$ on **every** sufficiently large actual input in the stated family, then $`\mathrm{NP}=\mathrm{RP}`$. It suffices to assume the guarantee at full address rank after the earlier affine and quadratic proof filters. In particular use $`q=4h`$ for the upper comparison on arbitrary corrections. The matching construction at that $q$ can require more than $h$ table positions.

## Compiling the best response

The reader recovers the size from the [arity calculation](../experiments/square_root_gain_from_the_dummy_public_differences.py). It finds the signed loops and their change controls. When $`N\lt d`$ use the [shared product screen](when-two-positions-beat-ordinary-parity-at-the-full-public-distance.md#the-set-of-active-indices-can-be-certified) to keep at most $N$ possible changing sites and fill to $N$ with arbitrary other sites. This step preserves every genuine change and also every change on a formal candidate satisfying the stated filters. With $`N=d`$ skip the screen. Choose a minimizing $w$, a uniformly ordered $q$-tuple of special sites and a uniform set of $w$ other sites among the $N$. The ordinary part starts with the parity of the latter.

Given a fixed real displacement of weight $r$, a random permutation of sites makes the hit pattern a uniform $r$-subset. For a specified subset of $j$ hits among the $q$ special sites, the expected outside parity sign multiplied by the indicator of this event is exactly $`C_j(w)`$. Multiply this sign by $`(-1)^{b_j}`$ where $`b_0=0`$ and, for $`j\ge1`$, $`b_j=\mathbf 1_{\{C_j(w)\gt0\}}`$. This gives the displayed price in expectation.

To implement it, label the selected cells and their signed change literals $`X_i,D_i`$ in the chosen order. Let $`s_i=\sum_{j\lt i}D_j`$ be an integer count. For $`q\ge1`$ add the following bit to the cut, with additions in the formula over the binary field.
```math
           b_1\sum_{i=1}^q X_i
           +\sum_{i=2}^q X_i(b_{s_i+1}+b_{s_i}+b_1).
```
The first term is ordinary parity. In the second term the only inputs are $`D_1,\ldots,D_{q-1}`$ and $`X_2,\ldots,X_q`$. Taking the difference on the two readings telescopes to $`b_j`$ after $j$ changes. In fact the construction works for any response indexed by hit count and zero at no hit. More generally one can use the increment of any given Boolean function on hit subsets along the ordered prefixes, removing the singleton terms to the ordinary parity.

The [chooser](../experiments/fixed_weight_responses_to_a_bounded_number_of_public_changes.py) computes integer spectra by the three-term recurrence. Unranking a uniform permutation modulo $`N!`$ uses its bit length plus the arity many fair bits. The clock is polynomial for fixed $q$, includes evaluation on arbitrary inputs and can fall back to a fair parity on a failed recognition. Nothing requires evaluating the formula's unique source.

## Information available in an actual printed gate

Use the preceding block law. Low share coefficients, all pads, and the initial latent polynomials are independent uniform. For high bits choose all but one share independently and set the final polynomial by the prescribed sum. Condition on distinct indices within the list of $r$ steps. The initial word is uniform and the change is a uniform $r$-subset of the block. We postpone removing zero endpoints.

Fix an effective description of a cut. Take the set of block vertices in the stated accounting and enlarge it arbitrarily to $q$ sites. Write $a$ for their initial bits, $x$ for the initial bits at the other $`N-q`$ block sites, and $b$ for all the passive initial bits outside the block. The displacement on the $q$ sites is $u$, and outside them it is $z$ within the block.

Freeze whole polynomials for inspected field intermediates, and those giving $a$ and $b$. In particular no inspected field intermediate depends on an unfrozen initial bit of $x$. Mark the rows used by inspected shares, including incident pads of inspected products and field intermediates of those pads. At most two rows per such inspection are needed in a step. For fixed $h$, among the $`2\log_2 d+3`$ shares there is always an unmarked row for large enough $k$. For the high bits take that row as the dependent one, which preserves the law under the sum constraint. The low bit aggregates remain independent uniform.

Use the [single-address share bijection](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row) for two lists with the same ordered pattern of hits on the $q$ distinguished sites, including the values on hits. Change only the low aggregate bits. The unmarked contributions and free incident pads permit the change, preserving every inspected protected product. A high share sum stays prescribed. The equality result at each observed vertex is unchanged, including the passive ones, so the final share additions there are preserved. The local array, latent and comparison positions are determined by incident endpoint bits, the hit pattern there and the remaining fixed data. No common output wire giving a variable parity of many array cells has been added.

Consequently the table sign product has conditional mean in $`[-1,1]`$ given the frozen data and the ordered pattern. It is independent of $x$ and of the specific values on the misses. Conditional on $u$, the order and locations of the hits are independent of the subset of misses, which is uniform of size $`r-|u|`$. Hence one can average out the ordered pattern. When $`u=0`$ the table sign product is exactly one because every inspected position agrees between the two readings. We allow the worst possible dependence on the remaining data when $`u\ne0`$.

### Charging all hits to one energy

Pull back the ordinary parity to its sign $`f_{a,b}(x)`$ on array readings. All common terms cancel. For a character $P$ on $x$, put $`g_P(a)=\widehat f_{a,b}(P)`$ with $b$ fixed. These quantities do not use any other frozen gate values. By averaging over $x$ and the misses, the contribution from a given $P$ is
```math
 C_0(|P|)g_P(a)^2+
 \sum_{u\ne0} C_{|u|}(|P|)\eta_u\,g_P(a)g_P(a+u)
```
where $`|\eta_u|\le1`$. This is the contribution to the conditional mean over **distinct** lists, already weighted by the probability of the given visible subset $u$. Replace each summand by its lower bound
```math
            -\frac{|C_{|u|}(|P|)|}{2}
                    \big(g_P(a)^2+g_P(a+u)^2\big).
```
On averaging over uniform $a$ the two energies agree for every $u$. Each $P$ therefore contributes at least $`F_q(|P|)\mathbb E_a g_P(a)^2`$. Summing gives at least $`-\mu_q`$ by Parseval, for each $b$. This proves the finite upper bound. [VisibleDisplacement.price](../lean/ThePriceOfAVisibleDisplacement.lean) checks the finite signed energy step in Lean. One may either average the nuisance data at each $a$ there or apply the pointwise lower bound first as above.

The sequence $`\mu_q`$ is nondecreasing. One may leave the last site unobserved while applying the charge for $q$ sites. Equivalently use the finite Fourier argument with one more distinguished bit and let the previously chosen mask either contain or omit it. In particular $`\mu_1=\mu_0`$ since either possible sign at a single hit agrees with one of those two ordinary masks.

## Allowing the chooser to see the formulas

Here are the details needed beyond the single-address computation. For scoring use weight $`W=\mathbf1_E/p`$, with $E$ all indices distinct and $`p=(N)_r/N^r\ge e^{-r}`$. Indeed these probabilities increase in $N$ and $`r!\ge(r/e)^r`$. Thus $`1/p=m^{O(1)}`$ even without a density gap. All shorter, including dormant, calls are scored with zero weight.

Take a prescribed collection of $`2^l`$ distinct addresses. At each one fix early values independently of the late coefficients. For any proposed description, conditional on the freezes above, the weighted sign products are independent through $`K=2k^5`$ addresses. Each unfrozen polynomial only enters such a product through its evaluated letter at the address. In particular a dependent high share is formed by the same sum constraint on each letter. Any intermediate inspection of that polynomial would invalidate this argument, hence the use of an unmarked row. The conditional mean is bounded below by the expression from the energy calculation **before** averaging over $a$, already summed over $P$. This bound is between minus one and one by Parseval and the probabilities of the hit patterns. It depends only on $`(a,b)`$. In the original unconditioned law it is again independent through $K$ addresses. Its expectation is at least $`-\mu_q`$.

Invoke the [two uses of the even moment](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#uniformity-after-the-clauses-have-been-read) with order $`2k^4`$, bound $`1/p`$ and tolerance $`\tau=k^3p^{-1}2^{-l/2}`$. The first use controls the conditional deviations. The second use controls the lower bounds involving the frozen initial vectors. Include the weight and the weight times legality as well. The union over the $`2^{O_h(k^4)}`$ effective descriptions leaves error probability $`\exp(-\Omega(k^4\log k))`$. In particular, except for this error, every returned cut has weighted mean sign product at least $`-\mu_q-2\tau`$, even if the cut was chosen after all coefficients were printed. The mean weight and mean legal weight are within $`\tau`$ of one and $`1-2^{1-d}`$ respectively.

For a single print take $`l=d`$ and the [guarded readings](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). Intersect the good event with genuine legality and distinctness at the true address, of probability $`p(1-2^{1-d})`$. Normalize on the legal formal pairs of exact distance $r$ to obtain the simultaneous upper bound.

For the actual input implication take $`l=\lceil Ck\rceil`$ with $C$ a fixed constant large enough to make $`\tau=o(m^{-c})`$. In the [one-row procedure](when-two-positions-beat-ordinary-parity-at-the-full-public-distance.md#uniform-computation-on-the-actual-words), use the same full-rank marker construction and replace one uninspected private chain end in each low address bit for synthetic scoring. The reservation is fixed separately for each possible support, independently of the late coefficients. Apply the preceding estimate to the uniform synthetic subspace with the high suffix zero. This allows all observed early values on it, including recomputed partial XORs. The synthetic score is at most $`(1+\mu_q)/2+O(\tau)+p^{-1}\exp(-\Omega(k^4\log k))`$. The genuine score is at least $`(1-2^{1-d})((1+\mu_q)/2+m^{-c})`$. Rescale by $p$ and use the same support partition, row hybrid, guessed offsets, list recovery and verification. The clock remains polynomial for fixed $h$. If the vertex restriction is an extra promise on a chooser only on promised prints, replace outputs exceeding it by a fair parity in the reduction using the **generator's** provenance. This truncation is not needed at $`q=4h`$. The verifier and the chooser itself never need that provenance.

## Tests and limitations

[Implementation](../experiments/fixed_weight_responses_to_a_bounded_number_of_public_changes.py) and [tests](../experiments/testing_signed_changes_against_the_local_spectral_bound.py) are signed at `cc7cc8e3c`. The reduced signed controls specify $r$ and $N$ at their test sizes and run the selection on every ordered size profile, grouping the permutations equivalent for the hit count. Only after forming each choice are the two original words compared. The production entry gets $r$ by inverting the arity. It does not depend on those test sizes.

* On each of two 62,994-name, 263,256-row signed inputs, using six eligible sites at distance two gives 12 of 20 choices for ordinary parity and 40 of 60 with two special vertices. Using eight sites gives 40 of 70 and 255 of 420. The actual senses of the change literals are recovered by the reader. The programs also test up to four distinguished sites.
* Forty exact spectra from four to ten sites agree with 8,490 evaluations of outside weights and arbitrary pattern-dependent responses, including responses that distinguish same-size hit sets.
* The large integer comparisons evaluate spectra only. They use up to 65,536 sites, and fixed-density tests with $`N=8k`$. At $`N=8192`$ the ratio $`\mu_2/\mu_0`$ lies between $`2^{313}`$ and $`2^{314}`$. A large ratio need not give a constant separation probability above one half.

The [energy step](../lean/ThePriceOfAVisibleDisplacement.lean) at `babb17154` imports [the permutation charge](../lean/RetainingOneSharedNoiseEnergy.lean). Both it and the new theorem passed in Lean 4.19 with trust zero and `propext`, `Classical.choice` and `Quot.sound`. Signed archives of the experiment and the Lean source replayed successfully. The reduction, local observation law, spectrum computation and compilation of the response are mathematical arguments and numerical checks.

```sh
python3 -B experiments/testing_signed_changes_against_the_local_spectral_bound.py
export scratch="$(mktemp -d)"
cp lean/RetainingOneSharedNoiseEnergy.lean lean/ThePriceOfAVisibleDisplacement.lean "$scratch/"
cd ../math
lake env bash -ec '
  export LEAN_PATH="$scratch:$LEAN_PATH"
  dep="$scratch/RetainingOneSharedNoiseEnergy"
  lean --trust=0 -DwarningAsError=true -R "$scratch" -o "$dep.olean" "$dep.lean"
  lean --trust=0 -DwarningAsError=true -R "$scratch" "$scratch/ThePriceOfAVisibleDisplacement.lean"
'
```

This result charges local exposure as well as ordinary argument count. It leaves a gap between the two for the unrestricted physical table budget. The algorithm's guaranteed advantage can be superpolynomially small at the full alphabet. Uniform BIAS remains open.
