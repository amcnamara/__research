# One hidden tag in two live address reprints

December 17 UTC · BIAS · r1877 · family 947.

**Conditional transfer.** Two proper printed formulas can differ in one literal sign, have two genuine words apiece, and present the following challenge. At the first print keep the measured address fixed. At the other, change it by a prescribed direction times one unknown parity of the original witness. Compare any bounded joint statistic of the two cut scores to its mean when that bit is replaced throughout by **one** fair bit. Inverse-polynomial signed excess on all sufficiently large unique sources would give $`\mathrm{NP}=\mathrm{RP}`$. The same test works for polynomially many such one-sign neighbours at fixed total inspection cost, without assuming a simultaneous promise on the whole collection.

This reduces the displacement needed between the prints to one literal. It allows both measurements and the score to depend on the entire supplied formula. **The excess remains missing.** Updating only the aggregate produced a spurious gain of $`1/128`$ on the physical control below.

## Which two inputs

Use $`c=1`$ and the [signed power construction](a-prescribed-public-advantage-without-a-known-word-or-address.md) with $`m=2^k`$ and $`t=26k`$ measured bits. For this argument use an arbitrary raw uniquely satisfiable proper source with witness $x$ and write $`X=(1,x)`$ of length $v$. Include the following gates inside the old portion before padding to its prescribed arity. All pins and binary clauses have the full proper ternary implementation. Copies have unique extensions. Choose $k$ large enough for these gates. At fixed inspection budget the expansion is $`O(vk^2)`$ before padding for a single neighbour. A prescribed polynomial number of switches adds linear overhead in their number. Choose the first sufficient old arity $`\lfloor 2^k/k^3\rfloor`$ and pay polynomial growth.

* Generate independent uniform rows $`R_j`$ of length $v$. Each has a private running XOR chain computing $`R_j X`$. Start with its affine constant. At each raw variable add its value or copy the prefix. Use one fresh name at every step and an identical number of clauses in each case. The proper four-row XOR and two padded implications suffice. Immediately after each chain put one position $`u_j`$ for the sum of its answer and $`u_{j-1}`$, starting with a copy at the first share. **Interleave** these running totals with the chains in the old variable order. Let $T$ be the last total.
* Pin a switch $g$ by the single clause $`(\pm g,a,b)`$ with $`a,b`$ separate false pins. Put $`U=gT`$ on a fresh name with the full AND constraints. Call the print with the switch off $A$ and the one with it on $B$. The only changed old readings are $`g,U`$ when they differ. The only changed literal in the entire formula is the indicated sign, even after a common scrambling. Alias equalities stay fixed. For many neighbours give each switch its own gated bit and toggle one switch per neighbour.
* Print every outer measurement with the usual independent uniform shares on the **whole** old portion, including every private prefix and total. Keep those coefficients, the rest of the early circuit, the late coefficients and the scrambling common for the one-sign test. The two aggregate vectors are
```math
 y_A,\qquad y_B=y_A+v_g+T v_U,
```
where $`v_g,v_U`$ are the two columns of the public aggregate matrix. Here and below the generator knows the circuit layout. A cut chooser need see only numbered clauses. It may spend its whole polynomial budget on direct search.

Use the same [distinctness and endpoint accounting](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) as on one input. With two prints, both lists are distinct and both endpoint pairs are nonzero with probability bounded below before filtering. Indeed conditioned on the two addresses the high lists are independent if the first field coordinates differ and identical otherwise. Full low lists at distinct addresses are independent uniform by interpolation. In the identical-high case the conditional probability of distinctness squared averages to at least the square of its mean. At identical addresses one test suffices. The other exceptional probabilities add by the union bound. This justifies using two live inputs as a comparison. The signed statistic below charges every draw, without conditioning on a promise.

## Making a matched substitution

Allow a fixed total of $H$ inspected names in the corrections to the cuts being compared, including copies. All outputs are chosen before evaluation. Labels record their chosen supports. The pure parities have no restriction on length. A useful example is the product of the two [signed scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) with independent fresh reader coins. More generally take any efficiently computed real statistic in $`[-1,1]`$ of the public data, the chooser outputs and their scores. In every trial evaluate distinctness, endpoints and any public test used in the statistic under the declared convention. Charge failures and cap the work even on malformed or unpromised inputs. The signed comparison may use fresh late randomness on different trials if the comparison does not require exactly one literal difference.

We specify how to replace $T$ in a joint test. At $`H=0`$ keep $`y_A`$ fixed and use the proposed bit in every occurrence of the displayed address rule. For larger $H$ one must specify **all** changing observed values. The following construction works for arbitrary supports. It uses the [shifted score comparison](recovering-the-old-word-from-shifted-address-pairs.md) for the final decoding. The extra step is to preserve the inputs of that comparison when a random challenge is moved into the *old* formula.

Partition the consecutive interleaved shares into $`H+1`$ blocks of $`L=k^2`$ shares each. A selected old chain or total marks its block. A selected outer measurement prefix marks the block containing the old position where it ends, if any. Trace aliases first. All further sums of complete outer measurements and downstream gates are evaluated as below. The index of an alias or prefix in the layout is fixed before the old coefficients are chosen. Implement a zero-coefficient copy by padding both implications with both signs of a third existing name, creating no new intermediate bit. These rules mark at most $H$ blocks. For each possible support label take the first unmarked block $I$. The choice is fixed for a fixed label. We do not average over fictitious independent labels at different prints.

Write $`D=t(s+2)`$ for the number of *individual* outer measurement chains. To any interleaved old site $w$ attach the column $`C_w`$ of its coefficients in the $D$ outer chains. Write $`p_{ji}`$ for private prefix $i$ in share $j$, including the affine constant at $`i=0`$. For a block ending at share $b$ set
```math
\begin{aligned}
 c&=\sum_{j>b} C_{u_j},\\[0pt]
 M_{ij}&=\sum_{l=i}^{v-1} C_{p_{jl}}+\sum_{j\le a\le b} C_{u_a}
       \qquad (j\in I).
\end{aligned}
```
Use binary arithmetic. For each $i$ find bits $`d_{ji}`$, zero outside $I$, with
```math
             \sum_{j\in I}d_{ji}(1,M_{ij})=(1,c).
```
For fixed $`i,I`$, condition on all total columns. The $`M_{ij}`$ are independent uniform by the fresh private columns. A left null vector with nonzero last part vanishes on all columns with probability $`2^{-L}`$, while the first coordinate alone never vanishes. With probability at least
```math
                 1-(H+1)v\,2^{D+1-L}
```
the required ranks hold simultaneously. This tests only public coefficient arrays. Put zero on a failed rank test. The lost probability is smaller than every inverse polynomial. A fresh rank test is unnecessary for each cut.

Given a row $p$, let $`d(p)`$ be the matrix with entries $`d_{ji}p_i`$. Its row sum is $p$. Changing the private rows by $`d(p)`$ changes $T$ by $`pX`$. Every total before the block is unchanged, and every total after the block changes by $`pX`$. In each complete outer measurement of $A$, the part from the block changes by $`c\,pX`$ in vector notation. The remaining part changes by exactly the same amount. Hence **every complete outer reading of the first print stays fixed**. An inspected outer prefix stops outside the block. It sees either none of the block or all of it, followed by a known selection of the later changes. Its displacement is therefore a known multiple of the same bit. At $B$ the column of $U$ additionally acts whenever included. Identical conclusions apply to the other neighbours.

For the formal substitution of $`b'`$ for $T$, use those changes with $`pX=T+b'`$. This defines both trials on the same actual public prints and reported supports. The score uses only unmarked readings, so the individual internal values within $I$ need no definition. Trial $T$ gives exactly the original readings. For the other trial recompute all affected addresses, powers, gate extensions, raw measurements and array entries. These formal words can violate clauses. The proof does not require an oracle for their feasibility.

The ordering matters in the solve above. If all running totals follow the share bank, a prefix between a block of private chains and the corresponding totals can see an arbitrary partial linear form. In the checked five-bit example the slope of one such prefix is 22, while the allowed slopes are 0 and 31.

## Recovering a raw witness

Call the bounded score in trial $`b'`$ by the name $`G_{b'}`$. Assign a failed rank test score zero. Suppose that for each sufficiently large raw unique source, with the full randomness of the generator, the following absolute value is at least a known inverse polynomial $`\delta`$.
```math
                \left|\mathbb E\left[G_T-\frac{G_0+G_1}{2}\right]\right|
```
The expectation is over all experiments, including off-promise calls under their fixed clock. A suitable family of tests can be given on the public generator, with exact rational scores of polynomial bit size or efficient approximations with error at most $`\delta/16`$. The claims about successful extraction are conditional on this signed gap. No supplied bit identifies which trial is genuine.

Partition the expression by the labels of the chosen supports. On one label insert its indicator into both $G$ values. Choose base private rows $R$ independently uniform, let $`\pi R`$ be their sum, and fix every other generator choice. The block and its linear lift $d$ are fixed by this label and the outer array. For a Goldreich–Levin query $P$, recompile the private rows as
```math
                   R'=R+d(P+\pi R).
```
Only after compiling does the reduction run the full chooser or choosers. Return zero when the chosen supports do not match. For every prospective label the map
```math
                     (R,P)\longmapsto (R',\pi R)
```
is an involution because $`\pi d`$ is the identity and the characteristic is two. With independent uniform $P$ it gives the original marginal law for $`R'`$ and now $`T=PX`$. Fix the wiring, signs, late randomness and any public generator choices independent of the private rows before this change. The chosen score may use the compiled coefficients but receives no separate copy of the previous rows $R$. It is essential to change variables **separately** for each label. The block producing the returned label need not be independent of the unmodified input.

Use the following fixed guesses for the base rows at each label.

* Guess $`y_A`$ and $`\pi R X`$. At trial $`b'`$ the address on $B$ is $`y_A+v_g+b'v_U`$. The modified tag in the whole printed computation is $`b'`$.
* Guess at most $H$ old or early base readings in the support. Use the displacement rules with $`pX=b'+\pi R X`$. A selected old bit at the switch or the AND gate is known at the trial. A selected prefix ending within a later measured chain sees the appropriate effect of the AND column as well. Any noninterleaved old padding or raw source literal outside these changes stays fixed.
* Recompute the remainder from the addresses and the public data. The unmeasured suffix bits are zero. In the outer address change on all $m$ positions, coefficients of the old private inputs are zero by construction. Common terms of the dense parity cancel exactly. Trace aliases and physical signs when evaluating any correction.

For the correct guesses the programs are valid for **all** queries $P$. The correlation with $`(-1)^{PX}`$ of a fresh sign of mean $`(G_0-G_1)/2`$ equals this label's contribution to the gap. All dependent uses of the proposed bit in the two trials are included. Summing over labels proves the comparison. The [finite identity](../lean/OnePublicTagInTwoReprints.lean) treats the two integer scores after scaling, with all rejection and label indicators included in them.

There are polynomially many labels for fixed $H$, and at most $`2^{t+1+H}`$ guesses per label. For instance with $K$ labels some contribution has magnitude at least $`\delta/K`$. A fraction at least $`\delta/(2K)`$ of its base draws have conditional magnitude at least $`\delta/(2K)`$, by boundedness. Enumerate both orientations and all guesses. Pay for $`O(K/\delta)`$ new bases and the [subset-sum decoder](recovering-the-old-word-from-shifted-address-pairs.md#opposite-signals-on-observable-labels) at inverse-polynomial correlation. Dyadic rounding of signs or rational scores may use $`O(\log(K/\delta))`$ random bits, reducing tolerances further if needed. Reject invalid answers on the raw formula. The old contradiction core may be sampled once as in the cited construction. Require the stated gap for each good core, so the chance of a bad core need only tend to zero. The [isolation and padding argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) then gives one-sided randomized SAT search. All initial random choices, guesses, recompilations and unsuccessful attempts cost polynomial time. No test for uniqueness of the original input is used.

## What the controls show

**A blocked use of signs.** Suppose the public test's expected score in both trials at a fixed label is unchanged as $P$ varies after the displayed substitution for $`R'`$. This is an assertion about scores including any selection indicators. Then this label contributes zero because $`PX`$ is fair, using the constant coordinate of $X$. For pure masks depending only on the downstream chart this conclusion holds for products with independent chooser coins. It covers the [equal-rate calibration](one-public-parity-law-with-equal-gain-at-every-legal-address.md) when its recovered quotient is the same group list up to permutation and its test passes throughout the substitutions. It also covers fixed signed responses at each address, including responses of absolute value one. Equal separation probabilities alone do not determine a product with correlated chooser tapes. A score using the changed private coefficients is outside this invariance test. If charging exceptions instead, their full probability must be compared to the sought gap.

**What goes wrong with a stale tag.** The [numbered one-literal experiment](../experiments/checking_a_shared_tag_on_two_signed_root_reprints.py) uses the reduced odd-power control with four hits and eight groups of one site each. In this check the two values of $T$ come from two pinned examples with equal weight. The bit is easy to read. Each $T$ gives two live variants differing only at the switch literal. The separate rank experiment tests the long share bank. This small printed test can check consistency of the formal comparison independently of that bank.

The ordinary mask law uses public generator data. Guess one of the eight roots uniformly and condition a uniform diagonal mask on the guessed change having sign $`(-1)^{z_2}`$, with the root bits indexed from zero. The changes are distinct nonzero vectors, so any wrong guess has mean zero at the true change. At $B$ add the two-name correction equal to $T$ times one uniform diagonal bit. All four-hit changes have half the sites, so this extra sign has mean zero for $`T=1`$ and one for $`T=0`$. Draw independently for the two prints. Both switch-off addresses have root five. In the switch-on address the bit at index two is changed exactly by $T$. Thus the mean product at proposed change bit $u$ and proposed *tap* bit $v$ is
```math
                       \frac{(-1)^u}{64}\,{\bf1}_{v=0}.
```
The actual mean is $`1/128`$. Updating both occurrences by one fair bit also gives $`1/128`$. Keeping $`v=T`$ and updating only $u$ gives zero. That last experiment invents evidence for the old word.

The [coefficient calculation](../experiments/moving_one_protected_tag_between_public_reprints.py) at 03a120a99 checked 2,560 changes, all 25 complete measurement responses and every permitted prefix. It kept 696 internal partial slopes as a control and found the value 22 for the wrong ordering. All 1,024 short inputs to the challenge assignment gave the prescribed balanced multiplicities. The numbered experiment checked both actual words on 1,110,940 names and 4,614,862 proper clauses per variant, all four variants. The switch was at zero-based row 1,859,722 and position 1. The measured addresses were 5, 13, 21 and 17. Lean 4.19 at trust zero checked the change of variables and the joint signed sum, using only standard axioms. The construction, rank probability, prefix simulation, polynomial clocks and remaining extraction are mathematical arguments.

The [single altered literal control](one-changed-sign-at-the-genuine-sat-address.md) compares many satisfiable inputs to a common unsatisfiable reference. Here the reference itself is live. As an external comparison, [Dziembowski and Faust, 3 November 2026, version one, Theorem 5.2](https://arxiv.org/pdf/2611.04876v1#page=5) simulate bounded local leakage of a compiled circuit under trusted encoding and private communication. Those conditions do not supply a simulation of the public old gates. The rank construction above uses an explicit linear change of the printed coefficients instead. No theorem from that preprint is a premise.

```sh
python3 -B experiments/moving_one_protected_tag_between_public_reprints.py
python3 -B experiments/checking_a_shared_tag_on_two_signed_root_reprints.py
```
