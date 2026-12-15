# Repeated coherent records at one public hash

A single real, nonnegative response table stays fixed. A group receives a fresh uniform classical seed and several identical pure mask records at **that same seed**. The receiver may process all the groups jointly and use the entire signed input. The number of groups and their sizes are specified in advance, with polynomial total size $Q$. A shorter use can be padded up to such a schedule.

* For the hard table ensemble of the [fresh-record comparison](simulating-clean-mask-records-from-independent-public-replies.md), there is a polynomial simulation from one ordinary measured group of the same size per requested group. It approximates the joint density **averaged over the fixed table**. An ordinary group has independent uniform masks and replies conditional on its seed. One mask per unrelated seed cannot generally reproduce this density.
* Consequently universal extraction with these pure records at inverse-polynomial correlation is equivalent, allowing a constant loss in promised correlation, to universal quantum extraction from the grouped ordinary examples. For the implication from pure to ordinary, the pure receiver must succeed for every fixed promised table. We do not simulate arbitrary specified suppliers.
* On a **unique** source an independent ordinary example per slot already suffices for a universal receiver. A fresh linear combination of the received hash equations produces a replacement law, losing a factor of the forced fraction in correlation. Width selection reduces that loss at extra sample cost. This works even for adversarial answers on dead histories. No oracle for a chosen mask or hash is used.
* The [blind public implication](simulating-clean-mask-records-from-independent-public-replies.md#a-blind-simulation-on-the-same-public-input) still holds with $Q$ counting **all copies**. For promised forced correlation $`0\le\delta\le\beta=0.1078127177\ldots`$ and $`Q\delta^2=O(\log n)`$, a universal polynomial-time receiver giving inverse-polynomial verified success would imply SAT in $`\mathrm{BQP}`$. This is a conditional implication with no such receiver constructed.

## What the average has to preserve

Use the [activation and forced law](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Let $s$ comprise both width indices, the whole list of affine rows including unused ones, and the polarity $z$. There are $S$ equiprobable seeds. Let $`N=2^D`$ be the number of masks. At each pair $`(s,h)`$ an ordinary law gives a binary reply $b$. Draw the orientation $b$ for each entry independently, then choose a random unit vector $`v_h`$ there by the [two-vector construction](simulating-clean-mask-records-from-independent-public-replies.md#a-table-distribution-with-a-common-amplitude). We suppress the seed in the subscripts. The choices specify one table, with conditional moments

```math
 \mathbb E[v_h\mid b]=\sqrt{1-\kappa}\,|+\rangle,\qquad
 v_h=\sqrt{1-\kappa}\,|+\rangle+\xi_h d_b,\qquad
 \mathbb E[\xi_h\mid b]=0,\qquad
 \mathbb E[\xi_h^2\mid b]=\kappa .
```

Here $`|+\rangle=(1,1)/\sqrt2`$, the public vector $`d_b`$ is a real unit vector depending on the chosen orientation, and $`0\lt\kappa\lt1`$. In particular the centered part can have negative components inside the simulator. Each actual table vector has nonnegative components. The transmitted state before averaging is

```math
 |\psi_s\rangle=N^{-1/2}\sum_h |h\rangle v_h .
```

For $t$ copies we need the mean of $`(|\psi_s\rangle\langle\psi_s|)^{\otimes t}`$. The tensor power of its one-copy mean can have a different SWAP expectation already at two copies. [Caro et al., version two, Theorem 5](https://arxiv.org/pdf/2306.04843v2#page=26) treat mixture examples and Fourier sampling. [Brakerski and Shmueli, version two, Section 4.1, Definitions 15–17](https://arxiv.org/pdf/1906.10611v2#page=13) describe permutation and odd-multiplicity matching for random phases. [Giurgica-Tiron and Bouland, version one, Theorem 1 and Section 2](https://arxiv.org/pdf/2312.09206v1#page=4) compare random subset moments on distinct tuples. The [common rejection calculation](forward-cubic-attempts-with-a-common-positive-rejection.md#keeping-different-counts-coherent) shows why measuring the positions of equal components can matter. The present table has an address-dependent covariance and a nonzero common vector. We retain coherent placement of measured directions among common ones.

## The projected density and its preparation

Project onto the space in which the $t$ mask addresses are pairwise distinct, without measuring the addresses. Write $`(a)_j=a(a-1)\cdots(a-j+1)`$ with empty product one. For every fixed table, projection has mass $`R_t=(N)_t/N^t`$. Assume $`t\le N`$ as holds eventually. Take one ordinary group at seed $s$ and do the following.

1. Draw $`k\sim{\rm Bin}(t,\kappa)`$ independently. Use its first $k$ measured mask and reply pairs. Reject this preparation on duplicate sampled masks. Discard all unused pairs.
2. Assign the $k$ distinct masks in their sampled order to $k$ distinct slots in a uniform coherent superposition of the $`(t)_k`$ injections. At each assigned slot write the mask and prepare the answer state $`d_b`$ of its measured reply. At each remaining slot prepare all masks uniformly by Hadamards and the plus answer.
3. Check distinctness of the full list coherently, measuring only the success flag. Abort on a collision. On success **erase the injection** by locating each sampled mask among the displayed addresses in superposition. Erase intermediate comparison and routing bits as well. Do not retain a record of which slots were assigned.

The choice of $k$ and the sampled pairs can be classical. Given $k$, the probability of passing both checks is

```math
 \frac{(N)_k}{N^k}\frac{(N-k)_{t-k}}{N^{t-k}}=R_t.
```

Consider any two ordered tuples of distinct addresses for the ket and bra. In the expansion of their matrix entry, a centered contribution at an address on one side must be matched by the same address on the other side, since otherwise it has zero mean. The matched addresses form a subset of their intersection. For a fixed subset of size $k$, average the paired directions using one common measured label per address. On all other slots put the plus vectors. The coefficient of this term is $`\kappa^k(1-\kappa)^{t-k}/N^t`$.

The simulator has exactly the same **unnormalized** coefficient. There are $`k!`$ sample orders for the subset, each with one placement on each side consistent with the displayed addresses. The weight is

```math
 \binom tk\kappa^k(1-\kappa)^{t-k}
 \frac{k!}{N^k}\frac1{(t)_k}\frac1{N^{t-k}} .
```

The two placements may be different. An unerased register would kill those entries. The identity proves equality for the entire projected density, including the address diagonal. Normalizing success divides by $`R_t`$ for every table. The calculation needs independence only on sets of at most $`2t`$ entries.

### Errors, gates and seed supply

Draw groups independently, with sizes $`t_1,\ldots,t_G`$. The chance that any two group seeds coincide is at most $`\binom G2/S`$. For distinct seeds, the argument applies jointly with $`2Q`$-wise independent table coins. For each fixed table the overlap of the normalized projection with the true product is $`\sqrt R`$, where

```math
 R=\prod_{i=1}^G R_{t_i},\qquad
 1-R\le\frac1N\sum_{i=1}^G\binom{t_i}{2}.
```

The pure-state trace distance is $`\sqrt{1-R}`$ and averaging can only decrease it. With preparation failures counted as zero credit, any complete receiver statistic in $`[0,1]`$ loses at most

```math
 \binom G2/S+\sqrt{1-R}+(1-R)+\varepsilon_{\rm gates}.
 \qquad (1)
```

There is no retry of a selected seed. We used one measured group per requested group. If the available samples are unrelated singletons, the cost of asking for repeated seeds cannot simply be dropped.

For each injection prepare a uniform integer below $`(t)_k`$ by recursively splitting the range in two and rotating according to the two counts. Unrank it into an ordered sequence of available slots and uncompute the integer using the inverse ranking. This uses polynomially many operations on $`O(t\log(t+1))`$-bit counts, as in the [collective measurement construction](collective-measurements-of-two-masked-energy-queries.md). Even a pairwise implementation of placement, locating and distinctness uses $`O(t^2(D+\log(t+1)))`$ bit comparisons and routing operations up to polynomial arithmetic overhead. Generate the binomial choice with $t$ coins and prepare the specified one-qubit directions by controlled rotations. For any polynomial total gate count, distribute $`2^{-n}`$ total error across coins and gates by polynomial-bit approximation, giving a negligible $`\varepsilon_{\rm gates}`$. This budget includes inversion of local preparation arithmetic. No inverse of the supplied table or example channel occurs. The preparation also charges full public input construction and final verification as below.

## Two implications for universal receivers

Let $p$ be the forced fraction among all $`SN`$ history pairs. Suppose the ordinary conditional reply law has forced signed correlation at least $c$. With the [choice of low-vector weight](simulating-clean-mask-records-from-independent-public-replies.md#fresh-seeds-good-tables-and-accuracy) $`w=3/8`$ the table correlation has mean at least $`\gamma c`$, where $`\gamma=(3/8)(\sqrt{41}/5-1)\gt1/10`$. Its variance is at most $`1/(pSN)`$. By Chebyshev a guarantee of verified success $L$ on every pure table of correlation at least $`c/10`$ costs at most

```math
 \frac{L}{pSNc^2(\gamma-1/10)^2}
```

from the guaranteed lower bound when averaged, in addition to (1). Here $`p\ge3/(32q)`$ and $q$ is the number of width choices. For inverse-polynomial $c,L$ both losses are negligible. This argument allows tables of unrestricted description length in the universal guarantee. Conversely measuring each copy of the promised fixed table produces exactly independent pairs conditional on the seeds. This proves the grouped equivalence, including on histories where no answer is required.

For the blind implication assume the isolated input has one source word $x$. Use [the existing boundary choices and override](simulating-clean-mask-records-from-independent-public-replies.md#reaching-the-boundary-with-short-table-descriptions). In the analysis draw each orientation independently in favor of the bit $`z+h\cdot E(x)`$ with probability $`(1+\eta)/2`$ for $`0\le\eta\le\delta/\beta+2^{-4n}`$. This definition includes dead histories. The prior argument gives polynomial-size private descriptions using $`2Q`$-wise independent entries. At override probability $`e=2^{-n}`$ the bad table probability is at most $`4/(pSN e^2)`$. Omitting the overrides changes joint success by at most $`Q\sqrt{2e}`$, since the expected single-copy displacement bound applies to each copy even on the same seed. Therefore the success $`L'`$ of the ideal placement simulator before guessing orientations is inverse polynomial after (1).

Generate the full seeds and masks publicly and use **fair guesses** on the residual directions. Conditional on all public choices, take an analysis likelihood factor $`1+\eta`$ on a correct orientation and $`1-\eta`$ on a wrong one. Draw the coins even on would-be collisions and let the final statistic vanish on all aborts. The conditional second moment for $k$ residual slots is $`(1+\eta^2)^k`$. Averaging over the binomial counts and applying Cauchy as in [the one-record likelihood comparison](simulating-clean-mask-records-from-independent-public-replies.md#a-blind-simulation-on-the-same-public-input) gives

```math
 (L')^2\le(1+\kappa\eta^2)^Q\,\Pr_{\rm fair}(\text{verified success}).
```

This uses all slot multiplicities, even when the number of seeds is one. It preserves inverse-polynomial success for $`Q\delta^2=O(\log n)`$. One can analyze ideal gates first and lose a negligible synthesis error on the final fair simulation.

As in [the original verification argument](simulating-clean-mask-records-from-independent-public-replies.md#original-witness-all-trials-and-cost), [Valiant and Vazirani, Theorem 1.1](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) or the explicit random linear isolation test supplies the single solution on an inverse-polynomial fraction of YES trials. Use deterministic gate extension with all actual names in the new tag. Cap every receiver call on all inputs, verify the original witness even on unpromised trials, and repeat polynomially. NO never accepts. Thus even for short privately described pure tables the stated universal receiver implies SAT in $`\mathrm{BQP}`$. A quantum SAT decider conversely suffices by ordinary verified search ignoring the records. The class equality $`P=NP`$ on this route would also require the external premise $`P=\mathrm{BQP}`$.

## Why fresh samples can fail to reproduce the same joint law

Consider even a public unique input with an easily known word. Write $`b_*=z+h\cdot E(x)`$ and fix $`0\lt\eta\lt1`$. Use two distributions of ordinary reply laws.

* Independently for each seed choose one secret sign of mean $`\eta`$. The ordinary reply at that seed agrees with $`b_*`$ on a positive sign, disagrees otherwise, using this same sign on every mask.
* Use fresh independent signs with that same mean on each sample.

In the first experiment the sign choices are made once. Averaged over them, the two experiments on $H$ fresh ordinary examples agree except for possible seed collisions of probability at most $`\binom H2/S`$. The first law has forced correlation at least $`\eta/2`$ except with probability at most $`4/(p S\eta^2)`$, since on a unique source the live event depends only on the seed. The second has correlation $`\eta`$. Conditioning away the exceptional first laws costs only that additional probability. Thus a uniform input and the actual verifier do not identify the experiment.

Form the two corresponding hard pure ensembles. Measure two identical copies at one seed and multiply their two signed agreements with $`b_*`$. For distinct masks their expectations in the two experiments are respectively $`\gamma^2`$ and $`\eta^2\gamma^2`$. For the same mask both copies use the very same vector in either experiment and the diagonal term agrees. The gap is

```math
 (1-1/N)\gamma^2(1-\eta^2).
```

It persists at constant size with constant parameters after removing exceptional laws or tables. The statistic is bounded in absolute value by one. Thus no procedure on polynomially many **fresh-only** ordinary examples can approximate the corresponding joint densities to vanishing trace distance for every promised law. This distinguishes simulations. It gives no lower bound on solving that public verifier.

## A replacement source from single observations

There is a useful exception for the **task** of universal extraction. Suppose $x$ is the unique solution of the given signed input. An ordinary example may have arbitrary errors dependent on the whole history. It suffices that its mean signed agreement on forced entries is $`c\gt0`$. The [earlier noisy parity comparison](passive-parity-examples-with-the-verifier-in-view.md#when-examples-actually-are-noisy-parities) allowed just deleting the hash for a particular channel. That deletion alone can now give zero correlation.

Read the width $m$ and the enabled affine equations $`Ax=a`$ from the supplied prefix. The formula and all trial positions use the [ordered public layout](one-witness-from-the-average-over-forced-histories.md#one-activated-input). In particular $A$ acts on **all original source names**, including any source auxiliaries. The linear block of $`E(x)`$ is the zero-padded bit representation of $x$. Let $J$ insert a vector into this block of a mask, zero elsewhere. From one measured reply $b$ with mask $h$ draw a uniform binary $m$-vector $r$ and output

```math
 h'=h+J(A^\top r),\qquad b'=b+z+r\cdot a
 \qquad\text{over the binary field}.
```

The receiver has the actual binary rows because the history is public. Computing the shift takes $`O(mn+D)`$ bit operations after reading them. It needs neither the true word nor an alternative evaluation of the response. The mask $`h'`$ is uniform since the shift is independent of $h$ given the original seed. The new signed agreement with $`h'\cdot E(x)`$ is the original signed agreement multiplied by

```math
 (-1)^{r\cdot(Ax+a)} .
```

Conditional on **the full original example**, including its answer, the multiplier has mean one on live hashes and zero on dead ones. In the latter case toggle any violated row to pair opposite signs. Thus the new unconditional correlation is exactly $`pc`$. We require no independence between the new mask and the new error.

For each group generate an independent, uniform, complete replacement seed. Use separate original samples and fresh row selections for every slot. Report each $`h'`$ with $`b'`$ offset by the **new** polarity. This gives independent pairs at the replacement seed. On that seed's live event the target again uses $`E(x)`$ and the event is independent of the new examples. The resulting forced correlation is still $`pc`$. No live test occurs in the sampler. This supplies the grouped simulation at pure threshold $`pc/10`$ from $Q$ ordinary independent samples. It creates a new admissible source and does not attempt the impossible universal density match just described.

There is a second schedule when $c$ is a supplied positive lower bound. Keep original widths up to $`j=\lceil\log_2(1/c)\rceil`$. On a unique source each width has live probability $`2^{-m}`$ and $`p\ge4/q`$ from the disabled rows. Positive widths each have weight at most $`1/q`$. Thus discarded signed numerator is at most $`2^{-j}/q\le c/q`$ and retained ordinary mass at most $`(j+5)/q`$. Conditioning the row shift on retention gives correlation at least $`3c/(j+5)`$. For a bounded implementation take at most $q$ independent ordinary samples per slot, accepting the first eligible one. Failure probability is at most $`(1-4/q)^q\le e^{-4}`$. Use an independent uniform mask and fair label on failure. This loses less than a factor two. The pure receiver can now be used at threshold $`3c/(20(j+5))`$.

The first schedule therefore costs exactly $Q$ ordinary examples, the second at most $`qQ`$. Charge their generation or acquisition on the **ordinary** clock, not just on live inputs. A supplied example is a resource. If an implementation takes mean ordinary cost $C$, the two schedules cost at most $`QC`$ and $`qQC`$ in expectation for sampling. A cap on total ordinary work larger than its expectation by $`2/L`$ loses at most $`L/2`$ in receiver success by Markov. A conditional-only clock needs its own [truncation argument](what-a-delayed-reply-costs-on-a-forced-public-history.md). Include prefix decoding, all replacement seeds, the polynomial public matrix computation with $`8\binom{B}{3}`$ slots for $B$ body names, both signed trials, the placement circuit and complete witness verification. This argument does not produce a biased sample from the formula alone. It assumes uniqueness and does not convert an example supplier on a many-witness formula to one for its restricted instances.

## Checks and next decision

[Signed calculations](../experiments/simulating_repeated_coherent_records_at_one_public_hash.py) at `edc3e4a4a` sum 14,336 weighted table contributions. On four masks the two-copy SWAP expectation is one for the same pure record, about 0.503220 for independent simulations at $`w=3/8`$ and $`\eta=1/2`$. For two through four copies all projected entries agree to within $`3.5\cdot10^{-17}`$. The projected traces are respectively 0.75, 0.375 and 0.09375. These small parameters deliberately exaggerate collisions. Leaving the slot assignment as work spoils the density in every case. The same-seed sign comparison gives a product gap of about 0.006229 at four masks.

The actual three-name control has the single little-endian word four. There are 256 signed witness checks with 40 acceptances, including the negative file, dead pins and both polarities. All 61,440 observed mask shifts across the tested rows, enabled or disabled, give uniform mask counts and exact paired cancellation. Here $`p=1279/2048`$. With live correlation $`1/2`$ and dead correlation $`-1279/1538`$ relative to the same word, dropping the hash gives zero and the shift gives $`1279/4096`$. Directly reading the surviving assignment from these particular clauses is cheaper.

[Lean](../lean/RepeatedMaskWeights.lean) checks the placement factor, two-stage survival, opposite-sign cancellation and the gap identity. From the adjacent Mathlib checkout with Lean 4.19 run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/RepeatedMaskWeights.lean`. All four declarations in `RepeatedMaskWeights` depend on `propext`, `Classical.choice` and `Quot.sound`. The operator identities and reductions above are mathematical arguments.

The searches included random subset states, binary phase moments, mixture-of-superpositions examples, repeated quantum examples and noisy parity with linear restrictions. No general priority claim is made. The result lets the public comparison focus on constructing a biased ordinary source or using information specific to a particular coherent preparation. Repetition alone does not remove the universal guarantee's cost.
