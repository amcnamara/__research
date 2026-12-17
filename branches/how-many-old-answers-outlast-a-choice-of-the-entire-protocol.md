# How many old answers outlast a choice of the entire protocol?

December 17, 2026. BIAS, family 947, r1880.

**Choose which old information to keep after seeing every measurement.** On a family of sign changes of any fixed unique old formula, the signed gap costs nearly the entire entropy of the changes. The upper bound allows a choice of the whole sending strategy from a large prior list, then an adaptive conversation. After the conversation the receiver may perform arbitrary computation. With $`s`$ question bits, $`n-g`$ old answer bits and $`2^u`$ possible physical actions, the scale on the family below is
```math
                        \sqrt{(s+u)/2^g}.
```
One reply chosen using a question attains the contribution of $`s`$ in polynomial time on the control. The $`u`$ contribution comes from the existing alternating mask result and can take exponential time in $`u`$. Neither construction is a chooser for the unrestricted problem.

## Quantifiers on the genuine experiment

Use the [two unconditional scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), including their distinctness factor, at $`c=1`$, $`m=2^k`$, $`m_0=\lfloor m/k^3\rfloor`$. Fix any proper uniquely satisfiable old formula on $`m_0`$ names with word $`x_0`$. Use a fixed outer layout and signing, independent of what follows. Let $`n`$ be a power of two with
```math
                k^6\le n\le m^{1/3},\qquad L=\lfloor m_0/n\rfloor .
```
For $`y`$ in the field of order $`2^n`$, flip the old names **in the old clauses alone** according to the coordinate string
```math
             V(y)=(y,y^2,\ldots,y^{L-1},0,\ldots,0)
```
padded to $`m_0`$ bits in one fixed binary basis. Only these literal polarities are changed. The old word is now $`x_0+V(y)`$ over the binary field. No power computation, copy of the seed, or extra promise is added to the old formula. All old intermediates are still measured as usual. The field can be constructed by a tower of quadratic extensions, adjoining a root of $`X^2+X+a`$ with $`a`$ outside the image of the binary linear map $`X\mapsto X^2+X`$. This image has codimension one. All generation costs are polynomial.

Take independent uniform $`y`$ and exterior including the full measurements and subsequent randomness. In the bound let $`\Delta_y`$ be the signed genuine mean minus the signed substituted mean **for this same fixed old input**, averaging all the original random choices and tapes. Thus a signed discrepancy is required even when the reader depends on the public print. Repeated hits get score zero. No successful public test, correct guess, chosen support, or promise event is imposed on the draws.

For any fixed correction size $`h`$ allow the following model. Conditioning and choice of descriptions are ways of bounding what a reader does, without supplying extra data to the original problem.

1. Mark the first $`h+1`$ summands of **each** of the $`26k`$ measured bits. In each such summand reserve the constant and the old coefficients at the $`n(L-1)`$ code positions. These reserved coins are independent uniform. Fix all other generator coins, layout, and both sides' tapes first. This fixing gives the **public data for choosing a library**, freely including the base formula and $`x_0`$. It excludes $`y`$ and the reserved coins and any derived information about them.
2. For those data prepare a library of entire deterministic old-side programs. Each includes the conversation tree with speaker and termination determined by the transcript. The old side may use $`y`$ and all fixed data. At each transcript prescribe a menu of at most $`2^u`$ possible actions. Menus count only mask bits on the array, together with the support and table of the correction. Common linear terms cancel. The menus can vary across programs and transcripts. They too are fixed before the reserved coins and $`y`$. A fixed fallback is charged. For large $`k`$, $`u=3k^4`$ allows every possible action since the array has at most $`2k^4+O(k^2)`$ positions and the correction needs $`O_h(k)`$ bits.
3. The receiver knows the whole exterior including **all** previously reserved coefficients. It may choose one program and its menus from the library and communicate this choice for free. It may then send $`s`$ further bits in any interleaving with at most $`n-g`$ old answer bits. The receiver has no direct access to $`y`$. All visible timing and control choices are included. It finally chooses any action in the reached menu with no computational limit, based on its entire view.

Suppose
```math
\begin{aligned}
 & 2k\le g\le3k,\quad 2048k\le u\le3k^4,\quad s\ge0,\\[0pt]
 & p=2^{\lceil\log_2(s+u)\rceil},\qquad 100kp\le n,\qquad
 \log_2|\text{library}|\le nL/(128p).
\end{aligned}
```
All bit budgets are integers. The last bound is on the logarithm of the number of available programs, **not** the size of their tables or the cost of preparing them. Then
```math
                  \mathbb E_y|\Delta_y|
                   \le O_h\left(\sqrt{(s+u)/2^g}\right).             \qquad (1)
```
In particular if $`g-2k-\log_2((s+u)/k)`$ is sufficiently large in terms of $`h`$, the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) cannot hold on all the promised genuine inputs. The signed calculation there leaves a margin of a positive constant times $`\sqrt{k}/m`$. This statement concerns that particular sufficient guarantee. The cutoff for reaching an arbitrary inverse polynomial need not be the same.

The preexisting [feedback comparison](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks) uses *independent* flips of **all** old names, and bounds the real mean. Short feedback there can produce much larger gains by asking for directions that vanish in selected rows. Here the powered family has $`n`$ bits of entropy, each tested in many coordinates. The observation model and the signed statistic also differ. I grant that comparison, the [test on small stores](one-parity-for-every-live-completion-of-the-partial-store.md), and the [separate feedback tests on measured bits](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md). The step needed here is a simultaneous bound on *whole adaptive partitions* at a small number of missing bits. A tail for a fixed cell can cost too much to union over this library.

## All cells of a fixed partition

Here is the distributional step. Fix one marked summand number $`j`$ to vary in all the measured bits, freezing every other coin. The true addresses $`Z(y)`$ consisting of root and low suffix are uniform in $`26k`$ bits and independent through any $`L`$ distinct values of $`y`$. Indeed $`1,y,\ldots,y^{L-1}`$ give the Vandermonde columns. Binary linear dependence with the common leading one would give field dependence, since the binary coefficients embed into that field. The old translation by $`x_0`$ is absorbed in the reserved constants by an invertible change of coefficients. The other measurements give fixed additive functions of $`y`$. In this argument only the listed summand varies.

Each action is assigned to the first $`j`$ whose private chains and their copies are avoided by its correction. A support of size at most $`h`$ has such a choice. As in the [reservation calculation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#from-reported-bits-to-the-paired-calculation), at a proposed address $`z`$ solve for those summand answers and recompute the downstream gates. Every tapped reading and the array difference are then independent of the varied coefficients at fixed $`y,z`$. A prefix sum after the replaced answer is determined by the other summands and $`z`$. The old-only common linear positions never have to be read. The measurement at which a partial sum is cut matters. This proof does not interchange two reservation rules. In (1) take this particular fixed reservation rule in defining the matched score.

Let $`A(y)`$ be the sign of $`\Delta_y`$, chosen before the draws. For any fixed action assigned to this $`j`$, denote its signed eligible score at the proposal by $`F(y,z)`$. Use
```math
        X(y)=A(y)\big(F(y,Z(y))-\mathbb E_z F(y,z)\big).
```
For other actions use zero in this comparison. The variables have modulus at most two and zero mean. Even the **entire collection of actions at a given point** is independent across at most $`L`$ distinct points, because only the common address at that point is used. No action is yet selected in the calculation. In particular dependence of the eventual output on a private prefix, or on the success of a reread, cannot justify omitting a cell.

Write $`N=2^n`$ and $`J=2^{n-g}`$. For one old program, answer its receiver turns by a fixed dummy string of $`s`$ bits, regardless of the print. This induces a fixed partition into at most $`J`$ nonempty cells $`C`$ of pins. Menus are fixed on each cell. Put
```math
   B_C=\sum_{a\text{ in the menu of }C}
        \left(\frac{\sum_{y\in C}X_a(y)}{\sqrt{|C|}}\right)^p ,
           \qquad B=\sum_C B_C .
```
The relevant maximum over actions will be bounded by this sum. For any even order $`v\le L`$ the normalized sum for one action has moment at most $`(4\sqrt v)^v`$. Expand the moment. Its terms agree with those of independent centered draws. For those independent draws the exponential bound $`\mathbb E\exp(tX)\le\exp(2t^2)`$ and tail integration give this estimate. For the exponential bound use the chord between $`\pm2`$ and $`\cosh(2t)\le\exp(2t^2)`$. Thus for integers $`i\ge1`$ with $`pi\le L`$,
```math
                  \mathbb E B_C^i
             \le \left[2^u (4\sqrt{pi})^p\right]^i .              \qquad (2)
```
Indeed $`(\sum w_a)^i\le(2^u)^{i-1}\sum w_a^i`$ for nonnegative weights. It is essential that the moment cost in (2) is independent of the size of the cell.

Take $`t`$ the largest even integer at most $`L/p`$. In our range $`t\ge L/(2p)`$. Expand the centered moment of order $`t`$ of $`B`$. The cells are disjoint. Each term uses at most $`pt`$ distinct addresses even after reusing the same cell, so its expectation is exactly as in an experiment with independent addresses at every point. Hence cell indices that occur just once kill the term. There are at most $`t^t J^{t/2}`$ remaining tuples by recording the equality pattern and one index per class. By (2) and centering, each contributes at most $`[2^{u+1}(4\sqrt{pt})^p]^t`$ in magnitude. Therefore
```math
 \Pr\left\{B>2J\,2^u (4\sqrt p)^p\right\}
          \le\left[\frac{2t^{1+p/2}}{\sqrt J}\right]^t
          \le 2^{-nt/4}.                                           \qquad (3)
```
Here $`\log_2 t\le k`$, $`g\le3k`$ and $`100kp\le n`$. This **second** use of centering is on the disjoint *cells*, not on additional independent copies of the print.

Union (3) over every dummy string and every program. The logarithmic cost is at most $`s+nL/(128p)`$, leaving failure $`2^{-\Omega(nL/p)}`$. For any actual receiver input and fixed program, its realized leaves are exactly some cells from these partitions, without splits. In fact any old input at the same dummy leaf gives the same old answers and therefore inductively receives the same actual questions. The selected cells are disjoint, have total mass $`N`$ and number at most $`J`$ by the old reply budget. One may extend each realized receiver string by zeros. Identical realized transcripts need be used only once.

For the actual actions put $`v_C=\sum_{y\in C} X_{a(C)}(y)`$. On the event above
```math
 \sum_{\rm selected} (v_C^2/|C|)^{p/2}
      \le 2^s\,2J\,2^u (4\sqrt p)^p .
```
Cauchy and the power mean inequality give
```math
  \left|\sum_{\rm selected}v_C\right|^p
       \le N^{p/2}J^{p/2-1} \sum_{\rm selected}(v_C^2/|C|)^{p/2}.
```
This last implication is [SelectedCells.feedback](../lean/PayingFeedbackOnceOnAllSelectedCells.lean), with the actual number of cells before bounding by $`J`$. Lean 4.19.0, `--trust=0 -DwarningAsError=true`, printed `propext`, `Classical.choice` and `Quot.sound`. The probability estimates and protocol argument are written.

Taking a root costs $`2^{(s+u+1)/p}\le4`$ for the menu and all dummy strings together. Divide by $`N`$, add at most twice the exceptional probability and average all frozen data. Sum over the $`h+1`$ choices of $`j`$. This proves (1). If more bits are missing, the same bound at $`g=3k`$ still holds by relaxing the answer budget. A library supplied after seeing the reserved rows would invalidate (3). For instance, a free partition by the sign being tested would itself transmit that sign.

## What the question buys

Here is a matching control for the $`s`$ term when $`s\ge u`$. Fix the layout and known old base of all zero pins. Give the old side the signed pins in that order. It can read $`y`$ directly. The same calculation works for any base with its old word given to the communicating sides, which is an extra premise. The reader on the pin control has no such extra data. Use any public compiler order that permits forward evaluation given a candidate old word. One program and two actions suffice after fixing coins. The response to a question will be just one bit.

Keep the first $`n-g-1`$ bits of $`y`$. In the remaining $`2^{g+1}`$ candidates split by the first $`\lfloor\log_2 s\rfloor`$ of their bits, obtaining blocks of size $`b=2^{g+1-\lfloor\log_2 s\rfloor}`$. The letter $`b`$ is local to this calculation. Use the fixed parity of the physical array positions corresponding to the quadratic
```math
                     \sum_{i=1}^{d_0/2} a_{2i-1}a_{2i}
```
on a latent endpoint $`a`$ of even length $`d_0`$. For a nonzero toggle the exponent of its change is an affine function of $`a`$ with nonzero linear part. At each candidate compute the signed eligible value $`D_i`$ of that action. Send the old side one bit per block saying whether $`\sum_i D_i\lt0`$ there. The one further old answer is the bit for the actual block. On a one use the indicated parity. On a zero use a fresh fair parity on the diagonal, fixed on the tape before the conversation and ignored in the decision. Eligibility ensures a nonzero diagonal change.

In any block the $`26k`$-bit addresses are distinct except with probability at most $`b^2 2^{-26k}`$, by the two-point property. Condition on all addresses, the hit lists, and distinctness of the addresses before exposing the initial latent values. Among the $`M`$ eligible entries the signs are independent through order four, since the uniform initial polynomials have $`2k^5`$ coefficients and the inputs are distinct. For the block sum $`S`$ one has
```math
        \mathbb E S=0,\quad \mathbb E S^2=M,\quad
        \mathbb E S^4\le3M^2,\quad
        \mathbb E(-S)_+\ge\sqrt{M/3}/2 .
```
The last bound follows by moment interpolation and centering, including $`M=0`$. The unconditional expected eligible count is $`p_* b`$ with $`p_*=\Omega(1)`$ from the [late law](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Use $`\sqrt M\ge M/\sqrt b`$ and charge the address collision event. The expected genuine sign averaged over the block is at most $`-\Omega(1/\sqrt b)`$. For the fixed parity the signed mean over all $`2^{26k}`$ substituted addresses has expected magnitude at most $`2^{-13k}`$ by the same two-point calculation. This bounds its cost even after selection. The fair fallback has zero signed mean.

The result holds at **each fixed** $`y`$ after averaging the generator. In fact replacing all seeds by $`y+c`$ for the same field constant $`c`$ permutes blocks and positions in them. Binomial expansion makes this change on the full list of field powers with the leading one an invertible affine change in binary coordinates. The translation by $`x_0`$ and the free constants in the uniform measurements preserve the joint address law. Thus the joint table over a block, seen from its specified entry, has the same law for every entry. Eligibility and the selected action depend only on that table and the late coins. This proves a negative signed difference of order $`\sqrt{s/2^g}`$ with polynomial work since $`2^{g+1}\le2m^3`$. Choosing a circuit that mixes the old flips into a new basis and then exposing just those input bits where they happen to be zero would not supply this argument. Here the complete feedback and reply are paid.

## The mask term on these same pins

Grant [the alternating masks, the covariance calculation and the capped draw](one-parity-for-every-live-completion-of-the-partial-store.md#sampling-on-the-same-list), including [the intermediate menu sizes](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#spending-the-larger-mask-list). This part is an application of r1875. Store $`n-g`$ prescribed bits of the seed alone. Enumerate all $`T=2^g`$ completions after the message in the known layout. Each completion gives a distinct measured address except with probability at most $`T^2 2^{-26k}`$. This time the entries have a powered dependence. The following checks show why that difference is harmless, including at $`T\le m^3`$.

* With probability tending to one at least $`T/100`$ entries are live. The expected live fraction is $`p_*\ge e^{-2-o(1)}`$. Two entries have independent uniform measured addresses. Except on a root coincidence of probability $`2^{-2k}`$, the two high lists are independent uniform and the low labels use distinct inputs. Hence the variance of the live fraction is $`O(1/T+2^{-2k})`$.
* With probability tending to one **every** root has more than $`5k/4`$ different high groups in its $`2k`$ hits. For $`G\ge512k`$ groups and $`v=\lfloor5k/4\rfloor`$ the failure probability is at most $`2^{2k}\binom{G}{v}(v/G)^{2k}=o(1)`$. This leaves more than $`k/2`$ groups with a single hit per root.
* Fix any subspace of dimension at most $`\eta d_0`$ on the toggle coordinates, with $`\eta`$ a sufficiently small absolute constant. Project injectively to a coordinate set of that size. Write $`l=d_0/G`$ for group size. At any root condition on all but $`a\ge k/2`$ singleton low hits. If the projected set meets the respective groups in $`b_i`$ sites, the number of projected outcomes is at most $`\prod_i (1+b_i)`$. The $`l^a`$ choices give distinct toggles before projection. Therefore the probability of a toggle in the space is at most
```math
                 \left(\frac1l+\frac{\eta G}{a}\right)^a
                    =\exp(-\Omega(k)),
```
by arithmetic and geometric means and $`G\lt1024k`$. Here an upper bound by this exponential is intended, allowing zero probability. The low draws are independent through $`2k^5`$ distinct measured addresses. The same factorial moment of order $`k^4`$ as in [the subspace test](one-parity-for-every-live-completion-of-the-partial-store.md#two-ways-to-make-the-covariances-small) keeps the exceptions below $`T/k^8`$ simultaneously over the $`2^{d_0^2}`$ possible spanning matrices. Indeed the bound per matrix is at most $`(2k^8\exp(-\Omega(k)))^{k^4}`$.

Now take the moment parameter $`j=\lfloor c\min(u,k^4)\rfloor`$ of that earlier calculation with a sufficiently small constant $`c`$. The $`2^{40j+24k}`$ matrices and the fallback fit the prechosen menu, with randomness fixed before the reserved coins. Its normalized variance bound $`2e^{4j}2^{-40j-24k}+2^{-\Omega(k^2)}`$ still vanishes after multiplication by $`O(T^2/j)`$. The same procedure thus gives negative signed contrast of order $`\sqrt{u/2^g}`$ for each fixed input over the generator. On a failed check the fallback must be independent of the decision to decline, so keep its fair coins separate. The uniform substituted score is controlled simultaneously on all the nonsingular masks by the cited result. No condition on the true trial passing public tests is used. The clock is polynomial for $`u=O(k)`$ and may be $`2^{O(u)}`$ in general. The two constructions together give the order in (1) on the control by using the larger term.

## Tests and limitations

[The four-point check](../experiments/asking_one_bit_about_the_candidate_group_on_the_signed_cut.py) uses the field of order four, the two coordinates of the seed and its cube, the reduced circuit seed $`400`$ and layout $`847`$. The receiver uses the layout and proposed words, never the genuine seed. Both words verified at all $`4614867`$ clauses for each old variant. At measured addresses $`5,29,12,28`$ the fixed signed scores were $`1,1,-1,-1`$. Two feedback bits and one old reply gave separation $`3/4`$ versus $`1/2`$ in the matched substitution. A separate calculation varied the first measurement row. All $`16`$ sign patterns occurred twice. Negative mean sign was $`3/16`$ using the single-block test, $`1/4`$ with two blocks, and $`1/2`$ with four. Choosing the two reply cells for free by the realized sign also gives $`1/2`$. This illustrates the importance of the quantifiers on the partition, without testing the growing-order tail.

```sh
python3 -B experiments/asking_one_bit_about_the_candidate_group_on_the_signed_cut.py
```

For the source comparison I first considered [Braulov et al., v1, Theorem 1.1 and Lemma 3.4](https://arxiv.org/pdf/2612.22834v1#page=6) and [Li and Zhong, Theorem 1.2](https://arxiv.org/pdf/2610.02407#page=6). Holding two points inside a flat of an AND circuit and controlling translation inside that flat do not normalize the unequal sizes of arbitrary reply classes. A derivative average over independent equal-reply draws weights classes by their squared masses, whereas the test here weights them by their masses. I also compared small-family extraction in [Alrabiah et al., v2, Theorem 1](https://arxiv.org/pdf/2405.10297v2#page=5). The entropy in one small cell can be only of order $`k`$. Its theorem concerns random low-degree polynomials on one source. I changed the pinning so that the full measurement gives many independent **addresses**, then centered a moment across disjoint cells. This differs from both the individual-source bound and the adaptive observation comparison. No independent priority judgment is claimed.

These bounds let the receiver redo arbitrary computations on all the exterior and all it has received. An algorithm that rereads the old print without respecting this description need not satisfy (1). On the pin control, for example, reading all the old pins recovers the seed, and a direct evaluation and check finds a separating site. This leaves the unrestricted comparison and both class implications open.
