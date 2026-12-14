# Sampling a dense score on an already correlated state

A classical sampler works for a fixed number of dense quadratic sign phases separated by products of one-site unitaries. Use a single supplied order. Require bounded real cross rank for each quadratic and an initial matrix product state of polynomial bond in that order. At any inverse-polynomial TV tolerance the whole measured word can be sampled in polynomial time. One choice of suffix tests controls every conditional law, another only total error. Neither needs to prepare a state conditioned on a rare prefix.

Use the [previous score and tie convention](sampling-dense-quadratic-signs-with-few-real-directions.md). The coefficient matrices may differ at every phase. The incoming state is supplied as products of matrices $`A_i(x_i)`$ of heights and widths at most $B$ with scalar endpoints. Use nonzero vectors and local unitaries with Gaussian rational entries up to common normalization. Finding this description for an arbitrary incoming circuit is outside the claim.

### Prior operations

Grant [Gopalan, Klivans and Meka, Theorem 13](https://proceedings.mlr.press/v23/gopalan12/gopalan12.pdf#page=7) on learning ordered branching programs, [Markov and Shi, Theorem 4.6](https://arxiv.org/pdf/quant-ph/0511069#page=12) on simulation by contraction, and [Bharadwaj, Rakhshan, Malik and Rabusseau, Theorem 1.1](https://papers.nips.cc/paper_files/paper/2024/file/86c1fd74fa25bd6be0072937803e0bd1-Paper-Conference.pdf#page=2) on sampling squared row norms of canonical tensor train chains. We use the last operation in reverse site order for suffixes and spell out a rational implementation. Here we charge all the different prefix-dependent errors of a learned sign against **one** set of suffix tests at a cut, then bound the physical error when feeding this state into the next score.

### Two measures at one cut

Write $`M_{p,s}`$ for the unnormalized amplitude at prefix $p$ and suffix $s$ after cutting at site $j$. Put $`r=\mathrm{rank}(M)\le B`$, $`Z=\lVert M\rVert_F^2`$ and $`P(p,s)=\lvert M_{p,s}\rvert^2/Z`$. Let $L$ and $R$ be the orthogonal projectors on the images of $M$ and $`M^*`$ respectively. Each has trace $r$.

* The suffix support measure is $`\pi(s)=R_{ss}/r`$. Since $`M=MR`$, the inner product bound on a row of $M$ and column of $R$ gives $`P(s\mid p)\le r\pi(s)`$ whenever the prefix has positive mass. This pays for any individual prefix.
* The ordinary suffix marginal is $`\mu(s)=\sum_p P(p,s)`$. Since $`M=LM`$, the analogous column bound gives $`P(p,s)\le L_{pp}\mu(s)`$. Suppose the disagreement event $`E_p`$ on the suffix depends arbitrarily on the true prefix but $`\mu(E_p)\le\rho`$ for each prefix. Then

```math
 \sum_p\sum_{s\in E_p}P(p,s)\le\sum_p L_{pp}\mu(E_p)\le r\rho .
```

The second method can lose an entire rare branch. It avoids computing the support projector. In both methods the same factor $r$ suffices in total. A diagonal identity on $r$ equally likely labels, taking the singleton $`E_p=\{p\}`$, saturates the marginal inequality.

### Charge a whole phase

Take $`n\ge1`$ sites. Allow norm error $`\lambda`$ and failure chance $`\eta`$ in one phase, both positive and at most one. Put

```math
 \rho=\frac{\lambda^2}{4nB},\qquad
 K=\left\lceil \frac{3n+\lceil\log_2(1/\eta)\rceil}{\rho}\right\rceil .
```

Use the [same diagram construction](sampling-dense-quadratic-signs-with-few-real-directions.md#learn-and-measure-on-a-bounded-clock) with $K$ independent draws from one of the two measures at each cut. Start with the empty representative. Append each bit to each current representative and merge extensions with identical sign responses on this cut's shared suffix panel. Keep a single representative in each class. Use its exact sign on the last layer. Optionally take all supported suffixes at any cut having at most $K$ of them. The former pattern count is independent of the choice of suffixes. At real cross rank at most $d$, there are at most $`W=(K+1)^{d+2}`$ states at any layer. At most $`2nWK`$ exact score evaluations suffice.

With exact draws the probability of merging any two prefixes whose disagreement has panel-measure greater than $`\rho`$ is at most $`n4^n e^{-K\rho}\le\eta`$, summing over all pairs at all cuts. Fix good panels. For any input $x$ compare

```math
 f\bigl(a_{j-1}(x_{\lt j}),x_j,x_{\gt j}\bigr)
 \quad\text{with}\quad
 f\bigl(a_j(x_{\le j}),x_{\gt j}\bigr)
```

where $`a_j`$ is the stored representative reached by the actual prefix through site $j$. For each prefix these are precisely two extensions compared by the merge, so the exceptional suffixes form an admissible $`E_p`$. The conditional law to charge belongs to the original input prefix, even when the representative has zero amplitude. Each cut therefore costs at most $`B\rho`$ in probability under the entering state's diagonal. The signs disagree on mass at most $`nB\rho`$ by summing, since the first and final signs of this sequence are the desired and learned signs.

Multiplying the state by the two signs gives normalized vectors at distance at most $`2\sqrt{nB\rho}=\lambda`$. Attach the diagram by taking the tensor product of each core matrix with the transition matrix at that bit, folding the signed output into the last site. The new bond is at most $`BW`$. A product of local unitaries mixes the two cores at each site without increasing this bond.

### Several phases on a bounded clock

At each of $`m\ge1`$ phases use the **constructed** current state to form the panels. No fresh assumption about the law of an inaccessible exact intermediate state is required. Conditional on prior panels the estimate still holds. The true sign is unitary and thus preserves the distance between the two entering states. Add at most $`\lambda`$ to this distance by replacing its action on the constructed input. Take $`\lambda=\eta=\epsilon/(4m)`$ for $`0\lt\epsilon\le1`$. Total TV before finite sampling errors is at most $`m\lambda+m\eta`$, including bad panels. This uses the pure-state distance bound on measurement TV and applies also to every terminal verification event.

The recurrence $`B_{\mathrm{next}}\le B(K+1)^{d+2}`$ is polynomial for fixed $m,d$ including dependence on the starting bond and $`1/\epsilon`$. It does not give polynomial cost for a growing number of dense phases.

### Get the suffixes from the supplied cores

Write $`M=XY`$ by cutting the product at the bond. Compute $`C=X^*X`$ and $`D=YY^*`$ by summing the two bit extensions at each site in forward and reverse order respectively. The rows of $C$ span the row space of $X$ by equality of kernels. Select rows $U$ of $C$ such that the corresponding rows of $`CY`$ form a basis. Use independent principal rows and columns of their Gram matrix $`CDC`$, retaining a new index just when the enlarged principal submatrix is nonsingular. This removes unused coordinates even with redundant bonds.

For the support measure initialize $`E=U^*(UDU^*)^{-1}U`$. Then $`Y^*EY`$ is the projector $R$. For the marginal use $`E=C`$. In either case the suffix weights are the diagonal entries of $`Y^*EY`$ and sum to $`\mathrm{tr}(ED)`$. For each suffix bit $b$ replace $E$ by $`A_i(b)^* E A_i(b)`$ and use the remaining suffix Gram to obtain the mass of this branch. Nonzero branches may be enumerated up to $`K+1`$ leaves by depth first traversal, visiting $`O(n(K+1))`$ nodes including zero siblings. A draw needs only a single traversal down the chain. The same method with the starting scalar one measures the final state.

For a bounded draw use the midpoint of a uniformly selected dyadic interval of width $`2^{-b}`$ in the unit interval. Multiply once by total weight and subtract earlier sibling weights while descending. Each atom's probability changes by at most $`2^{-b}`$ by rounding endpoints, so TV is at most $`2^{n-b}`$. If $`K_*`$ bounds every panel size from the recurrence, take

```math
 b=n+\left\lceil\log_2(4(mnK_*+1)/\epsilon)\right\rceil .
```

Couple each draw to its ideal version conditional on all earlier draws agreeing. The sum of failure probabilities, including terminal measurement, costs at most $`\epsilon/4`$. Together with the phase charge this is below the target. Every draw takes polynomial time even for an exponentially small nonzero branch. Use exact rational arithmetic, clearing common denominators per site. Products along the chain have bit length bounded by the sum of the per-site bit costs plus logarithms of the numbers of paths summed. Those logarithms are polynomial. Gram inversion uses polynomial-size determinants, and its denominator is carried once in $E$. No inversion is inserted into the state cores. For fixed depth all this remains polynomial in the displayed input and accuracy parameters.

The [Lean check](../lean/SuffixPanelWeights.lean) verifies the squared coordinate inequality from the inner product representation and the summation for arbitrary prefix-dependent events given pointwise domination. Both declarations passed Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The projector construction and phase composition above are mathematical arguments.

### Original verifier and failed controls

Run `python3 -B experiments/sampling_a_dense_score_on_an_already_correlated_state.py --physical`. The [checker](../experiments/sampling_a_dense_score_on_an_already_correlated_state.py) uses real integer cores. For 12 sites, fold low and high groups of six measured bits by XOR and XOR with 34. Of 64 completions per file, the three 577,080-clause inputs accept 35 alone, 35 and 28, and none respectively. The seed 27 tests use 64 trials per cut and 64-bit midpoint draws for weighted panels. They are short diagnostic panels. The theorem uses fresh independent bits with the stated budgets. The controlled rank test for four equiprobable labels uses the order 0, 2, 1, 3 because the first site is the low bit.

**Two actual scores.** Start uniform and apply the sign of $`5000000-t^2-4000t`$, with $`t`$ the spin sum weighted by $`(-1000,-1000,1,\ldots,1)`$. Its only negative inputs have both low bits one. The learned first sign is exact on all 4,096 inputs. After Hadamards the amplitudes on labels 0 through 3 are $`(1,1,1,-1)/2`$, with nothing elsewhere. The second sign, for $`n=12`$ and spin sum $u$ weighted by $`(-1,1,\ldots,1)`$, is the sign of $`3n^2-1-u^2-2nu`$. It is negative only on label 1. Both quadratic interaction graphs are complete with real cut ranks one.

Apply Hadamards to just the first two sites after this second sign. The true output is label 1. The support, marginal and exact small-support enumeration all return that law, with terminal bond at most four and accepted masses $`(1,1,0)`$. The uniform panel at the second phase misses the isolated input. Its output is uniform on labels 0 through 3 and the accepted masses become $`(1/4,1/4,0)`$. A direct classical calculation on the four labels also solves this designed example.

**An exceptional prefix.** Supply the normalized state proportional to $`a\lvert 0^n\rangle+\lvert 1^n\rangle`$. Apply the sign of $`(2\mathrm{wt}(x))^2-(2n)^2`$ with positive ties. Only the all-ones word gets the positive sign. After Hadamards the true probability of label $y$ is

```math
 \frac{(a-(-1)^{\mathrm{wt}(y)})^2}{2^n(a^2+1)} .
```

This also gives an elementary direct sampler using parity. For $`a=1`$ both weighted panels recover the exact law, with accepted masses $`(1/32,1/16,0)`$. A uniform first panel misses the all-ones suffix with probability at least $`1-K/2^{n-1}`$. On a miss both first bits go to the zero representative. All later signs are negative, the final law has TV error one, and the checked run gives zero on all three files. The TV failure persists as $n$ grows at any polynomial panel size.

For $`a=4096`$ each nontrivial cut still has two equiprobable support atoms but their ordinary marginal weights are in ratio $`4096^2:1`$. In the checked run the marginal method loses the entire conditional for first bit one. It incurs total measured TV $`8192/16777217`$. The support method is exact in the same test. A separate unused-bond control returns support rank one. The calculations compare measurement procedures. Low rank alone gives no lower bound on the probability of verifying a witness.
