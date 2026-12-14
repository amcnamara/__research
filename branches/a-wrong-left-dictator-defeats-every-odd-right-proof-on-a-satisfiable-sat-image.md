# A wrong left dictator defeats every odd right proof on a satisfiable SAT image

On an explicit satisfiable family of the actual positive-noise reduction, fixing the left proof to evaluation at the all-zero old word has the following consequence. Every shared scalar right proof that passes all zero-noise parity diagnostics with that left proof gives a failing coherent exterior on the positive-noise print. The right function may be nonlinear. All actual pivots can then be reoptimized and another $`N/20{,}000`$ exterior sites can be edited. The loss still exceeds $3s/32$. The all-one old word gives a perfect ordinary witness on the same input. This obstruction applies to the dyadic schedule $`\delta=2^{-b}`$, $`b\ge25`$, $c=1/35$, at the registered signed printing accuracy and any outer repetition $u$ sufficient for its promised NO soundness.

## A starting word for every degree-five input

There is a deterministic polynomial-time choice of old bits with at most $3/7$ of the occurrences on a scope incompatible with those bits, in the sense of the shared-character constructor. Call a scope heavy if it has at least four distinct forbidden corners. Its at least four clauses use four of the at most five occurrences of each of its three variables. Different heavy scopes are disjoint. Fix any jointly allowed corner on each of them. Among $h$ heavy scopes the heavy clauses have mass at least $4h$ in counts. At most $3h$ outside clauses touch a heavy variable. Charge every such outside clause as incompatible regardless of its signs. On the remaining scopes the uniformly fair free bits hit one of their forbidden corners with probability at most $3/8$. This bounds the expected total incompatible fraction by $`\max(3/7,3/8)=3/7`$. Set each free bit by conditional expectation on the remaining scopes. Every light scope spans the full affine cube and each heavy scope was assigned an allowed corner. Thus the returned word needs no subsequent patch. [Input-only seed and shared table](../experiments/odd_right_labels_for_conditioned_folded_sat_queries.py)

This strengthens the previously derived $`u>28\cdot10^9`$ necessary scale. The expected support $M$ of the per-question character on **every** old input is now at most $`(1+2\cdot3/7)^u=(13/7)^u`$. Write $t=2^b$, $g=71b+35$, $`A=b+g(t-1)=\log_2(1/e_{\min})`$ and $`j=\lfloor74t/100\rfloor`$. The printing factor is $`C<101/100`$. If $`e_{j+1}(13/7)^u\le1/128`$, the elementary price bound gives native loss at most $`C[j/t+(1-j/t)/128]/8<3/32`$ even on a strict NO input. Consequently any parameter with the required soundness satisfies
```math
 u\log_2(13/7)> b+gj-7 .
```
In particular $`u>50\cdot10^9`$ at $b=25$. For all $`b\ge25`$, $`b+gj-7\ge(7399/10000)A`$, by $`t\ge2^{25}`$ and the floor error at most one. The integer inequalities $`13^{200}<2^{179}7^{200}`$ and $`7^9>2^{11}3^9`$ give
```math
     \log_2[e_{\min}(7/3)^u] > A/128 .
```
Here $`(7399/10000)(2200/1611)>129/128`$. This deduction uses just promised NO soundness and the actual positive-noise price of an emitted word. [Full copying bound and the schedule](positive-noise-prices-for-shared-right-characters-on-the-sat-reduction.md)

## Every zero-noise solution at the fixed left word

Take all-positive clauses on the simple three-part cyclic scopes $`(a_i,b_{i+j},c_{i+2j})`$, $`0\le j<5`$, with equal parts of size greater than five. Every exterior question has $u$ disjoint clauses and the chosen left word violates each one. Let $`B_R(g)`$ be any induced scalar folded right function on that question's $7^u$ satisfying points. At zero noise, exact oddness for the left dictator at $x$ gives
```math
             B_R(g\,f\circ\pi_U)=f(x|_U)B_R(g)
```
for every choice of one variable per clause and every $f,g$. This follows from $`g_2=-g\,f\circ\pi_U`$ and oddness under simultaneous sign reversal. Restricting the diagnostics to proper exterior pairs gives the same equations. A nonconstant $f$ pulls back to a nonconstant function since every selected-variable assignment has a satisfying extension. Hence the two right masks are different even after folding. For constant $f$ the identity already follows from folding.

Comparing Fourier coefficients, every $`\beta`$ of nonzero weight in $`B_R`$ must project in parity to the single point $`x|_U`$ for **each** such $U$. By the product-of-Fano-lines argument it has size at least $(7/3)^u$. This implication allows arbitrary signs and magnitudes in the Fourier expansion. The weights $`\widehat B_R(\beta)^2`$ are independent of $U$ once $R$ is given. [Odd projection and support bound](zero-noise-folded-sat-tables-admit-an-odd-word-on-every-input.md)

Under positive noise the conditional mean of $`B_R(g_1)B_R(g_2)`$ at $R,U,e,f$ is the sum of its squared Fourier weights times the single-character kernels $`K_\beta(f)`$. The uniform first query cancels cross terms. If $`s_z`$ are the fiber sizes and $`S=\sum_z\min(1,es_z)`$, the exact kernel has
```math
       \|K_\beta\|_2^2=\prod_z\frac{1+(1-2e)^{2s_z}}2,\qquad
       \|K_\beta\|_2\le \exp(-S/5).
```
Håstad's Lemma 6.9 for disjoint clauses gives $`\mathbb E_U[1/S]\le(e|\beta|)^{-1/35}`$ when $`e|\beta|\ge1`$. Since $`\max_{S>0} S\exp(-S/5)=5/\exp(1)<2`$, the mean kernel norm over $U$ is at most $`2(e|\beta|)^{-1/35}`$. Thus the averaged absolute conditional correlation $`\chi=\mathbb E_{U,f}|\mathbb E[B_R(g_1)B_R(g_2)\mid U,f]|`$ is at most $`2^{1-A/4480}<2^{-100}`$ by the scale proved above. This estimate holds regardless of identifications of right tables across different outer questions. [Håstad, JACM 48 (2001), Lemma 6.9](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=40) · [Fixed-question kernel calculation](which-questions-a-folded-pivot-tester-may-see.md)

## Price after optimizing the printed pivots

Write $`\zeta=2^{-25}`$ as an upper bound on the proper-row deletion, relative-rounding and pivot replication tolerances. Trimming costs at most $`q/(1-q)+\rho<3\zeta`$. The total variation of the single-row distribution from before these changes is at most $`5\zeta`$. As $`\chi`$ is the supremum of a bounded signed conditional score over tests on the left query, it increases by at most $`10\zeta`$. The printer pairs each row with its two-exterior-sign complement during selection, so the two signed exterior bits have fair marginals in each bank. Their variation from independent fair bits is half the absolute conditional product.

Couple the 15 draws in both banks to fair bits, keeping the old pivot distribution and signs balanced. The total mean cost is at most $`15(\chi+10\zeta)`$. For a coherent exterior the subsequent injection into distinct clone indices preserves every sampled value and has the same multiplicity for each indexed tuple. Ceiling weights for old pivots, the thin connector fraction and subsequent full-star complement partners give final variation at most $`15\chi+200\zeta<1/20{,}000`$. Coherent truth values remain the same under every allowed signed socket exchange. These are bounds on the empirical exterior word distribution of the printed formula for each qualifying proof. [Full signed tuple coupling](the-whole-signed-exterior-word-in-a-pivot-star.md) · [Connector and lift accounting](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

For independent fair exterior bits the optimized loss fraction is $`\mu=\mathbb E\min(X,Y)/30`$ with independent $`X,Y\sim{\rm Bin}(15,1/4)`$ and $`\mu-3/32>15/100000`$. Optimized loss at one star has range zero to fifteen. The variation bound therefore loses at most $1/40000$ in normalized loss. Changing $N/20000$ exterior bits can save at most $DN/20000=2s/20000$ additional rows. The combined saving is smaller than the fair margin, even when every pivot is chosen after these edits. The named microscopic loss dominates the optimized ordinary score. The conclusion concerns coherent copies of right tables subject to the specified fixed-left diagnostics. Producing right answers with a different left proof remains available, as the explicit all-one witness illustrates. [Fair mean and named lower bound](conditioning-zero-loss-native-moments-on-a-few-parity-observations.md)

For a one-clause test, all folded Boolean functions satisfying these fixed-left diagnostic identities were enumerated by the eight cosets of the affine translation space on seven labels. Their Fourier support and all signed noisy conditional products were checked directly from the complete truth tables. [Exact nonlinear functions, seed costs and precision bounds](../experiments/check_nonlinear_zero_noise_tables_at_the_positive_verifier.py)
