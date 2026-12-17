# When the printed address reader combines overlapping views

December 17, BIAS, family 947, r1879.

**A lower bound on readers.** Take the [constant comparison on genuine pairs](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) at $`c=1`$ and fixed $h$. Write $`n=\lfloor 2^k/k^3\rfloor`$ for the old length. There are proper old inputs with varying signs only on designated pins such that the following readers cannot meet that comparison's sufficient constant on every sufficiently large member.

* Fix the public generator coins, layout and reader coins. Suppose each output bit, including the indices and table of the correction, has binary degree less than $`p=\lfloor\log_2 n-4\log_2\log_2 n\rfloor`$ as a function of the pin values. This condition is on the output, with no restriction on the intermediate calculations.
* More generally, allow $p$ parties, each seeing **all but one row** of pins, with all remaining clauses, every measurement coefficient, the entire wiring, public polarity changes, permutation and coins supplied. The polarities encoding the missing pins themselves stay hidden. After a bounded exchange they may XOR their $p$ arbitrary output strings of the full length. Even the old solution can be precomputed and stored. Access after seeing the fresh coefficients is charged below.

The proof compares the actual two solutions with the substituted evaluation of **the same cut**. It also bounds attempted planted observations before any refutation theorem is used. The [previous certificate obstruction](when-an-average-address-gain-is-hard-to-certify.md) allowed arbitrary readers but required a particular proof of gain. Here there is no such proof hypothesis. The access restriction is essential. A party that sees all rows together after the measurements can simply evaluate the gates on these old instances.

## A family with nonzero mixed differences

Use $`p\ge2`$ rows and $B$ blocks. Each entry $`X_{ji}`$ of the $p$-by-$B$ matrix of inputs is an $r$-bit string, interpreted as the coefficients of a binary polynomial of degree below $r$. All input bits are independent and uniform. Pin them and compute in the polynomial ring over $`\mathbb F_2`$, with no reduction in degree. Among the old positions keep **every coefficient** of

```math
                     V_i(X)=\prod_{j=1}^p X_{ji},\qquad 1\le i\le B.
```

Use ordinary successive convolution, with a fresh AND for each coefficient product and XORs for the sums. A one-term sum already has its product position. With the pins, this takes at most

```math
 pr+2r\sum_{j=1}^{p-1}\big(j(r-1)+1\big)\ \le\ (pr)^2
```

positions per block. Make the truth tables complete on each triple and encode each unit by four ternaries on that bit and two other distinct names. For the units one can always use fixed separate names, or choose the other two cyclically with enough space to avoid duplicate scopes. Spare positions are pinned to zero. Thus every matrix gives a unique old word $`w(X)`$. Use that actual input in the [ordinary signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). The number and locations of old positions and clauses are fixed. A fixed admissible layout is enough. In particular there is no sorting by the changing polarities in this choice of presentation. One may give the reader the pin chart. Write $`W(X)=(1,w(X))`$.

Take two independent samples of every whole row. For each of the $`q=2^p`$ corners $`X^\omega`$, use row copy $`\omega_j`$ at row $j$. Then

```math
 \sum_{\omega\in\{0,1\}^p} V_i(X^\omega)
         =\prod_{j=1}^p(X_{ji}^{0}+X_{ji}^{1}).
```

This vanishes precisely when some pair of entries in this block coincides, by absence of zero divisors. So the simultaneous collision probability over the full output vector $V$ is

```math
             \theta=\big(1-(1-2^{-r})^p\big)^B .
```

The [Lean step](../lean/CancellingTheReservedProductOnAnAddressCube.lean) at `a9d47e9af` proves this criterion on one block and the cancellation bound when the exceptional cubes are counted separately. The same argument with one block and independent rows of min-entropy at least $s$ gives collision probability at most $`p2^{-s}`$.

## What the public calculation may use

The comparison is with [Chattopadhyay and Goodman, version 1, Theorem 2](https://arxiv.org/pdf/2506.12595v1#page=5). They construct a three-source extractor resilient to number-on-forehead communication even at polylogarithmic min-entropy. Here we need the actual affine address of all old gates, an adaptive choice of measured positions, and access to functions of **all** rows before the reservable coefficients are seen. We use the usual cylinder argument of [Viola and Wigderson, Lemma 3.4](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=20) and [Lemmas 3.9 and 3.10](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=22). The extra step is to put joint old information inside the corner average, and average the actual untouched coefficients there. Conditioning the row distribution on the precomputed data could lose independence.

Here is a precise access rule. A sufficient implementation builds a table of arbitrary functions of all old inputs before drawing the measurements. More generally fix all public coins and data independent of $X$ except for the fresh matrix $U$ specified below. The table may use those frozen data too. Its stored functions of $X$ must be independent of $U$. This requirement must hold for each reservation used in the proof.

* The players see $U$, the frozen data and their respective rows of information. Player $j$ misses row $j$. A communication bit may be any function of the speaker's view and the public history. At most $b$ bits are sent. The speaker and the timing are public functions of the data and history. Randomness may be public after freezing.
* Requests to the table can be arbitrary functions of the public data, **including $U$**, and previous messages and replies. All players get the replies. At most $`\ell`$ reply bits are used. For each fixed communication string there are at most $`2^d`$ possible ordered lists of requests. Only this many lists are allowed as $U$ and the replies vary. Pad histories to the caps. For a fixed request list the entire reply string is a function of $X$ independent of $U$. Advice common to all draws costs reply bits but no request bits.
* Each player outputs an arbitrary string from its view and the public history. The reader takes their bitwise XOR. This is free even for a dense mask. A mask and correction can use one common transcript. We give the reader $`j_0=O_h(\log n)`$ additional output bits for the correction, including all names and the full table. Any unused code is interpreted by a fixed default. The output rule is defined on the whole generator, including losing draws.

A degree less than $p$ in the binary multilinear basis gives exactly such an XOR with zero communication and no lookups. Assign each monomial to a missing row. This also works for arbitrarily many monomials of higher degree provided every monomial misses some row.

## The calculation with a lookup chosen after the measurements

Fix the above data. Let $U$ be an independent uniform matrix with one column per coefficient of $V$. For any nonzero row selector $a$, consider the sign

```math
                 f_U(X)=(-1)^{a^\top U V(X)}.
```

We claim that for **every** function $`A(X)`$ of magnitude at most one independent of $U$, and every parity of the reader's output bits with sign $`T_U(X)`$,

```math
 |\mathbb E_{X,U} A(X) f_U(X) T_U(X)|
       \le 2^{b+(1-1/q)\ell}\big(2^d\theta\big)^{1/q}.
 \qquad (1)
```

In fact the parity mask on the output may itself be public and depend on $U$. To see the bound, fix a communication string $`\gamma`$ and reply string $v$. For fixed $U$ these determine a putative request list $s$. Its reply condition is $`I_{s,v}(X)`$, the indicator that this list would return $v$. For each fixed $s$ these indicators are disjoint over $v$. All the remaining tests that the transcript is followed, and the output sign, factor into $p$ functions of magnitude at most one each missing its own row. Indeed each message is tested by its speaker using the fixed past, and each final parity factor is local to one player. An impossible history contributes zero.

For a function $F$ define $`R(F)=\mathbb E\prod_\omega F(X^\omega)`$ on the corner samples above. The cylinder inequality bounds the magnitude of the $X$-average for this history by $`R(A I_{s,v} f_U)^{1/q}`$. This is the real version of the cited repeated Cauchy–Schwarz step, which holds also for bounded weights. For the first step, squaring and averaging over the rows other than row one removes the factor missing row one and introduces a second copy of row one. Continue with successive rows. The final expression is nonnegative.

For a **fixed list** $s$, sum these nonnegative powers before taking roots. The average over $U$ of the product of the $q$ signs $`f_U`$ is zero unless the sum of the corner vectors $V$ vanishes. The product of the remaining weights is independent of $U$. The sum over $v$ of their absolute products is at most one by disjointness. Thus

```math
                  \mathbb E_U\sum_v R(A I_{s,v} f_U)\le\theta .
```

For the chosen lists, bound the sum of these powers by the sum over all possible lists, at cost $`2^d`$. The communication strings cost $`2^b`$. Finally Hölder on the uniform $U$ draw and the at most $`2^{b+\ell}`$ histories gives (1). In particular choosing a small number of table addresses after seeing the matrix and seeing all its replies are charged differently.

## Every physical correction and the actual cut

Write $`t=26k`$, $Q$ for the $t$ aggregate affine measurements of the old word. Use the [two signs and the reservation](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) from r1871. In particular the scored sign is zero unless the full hit labels are distinct. Let $`D(X)`$ be the actual mean signed score minus the substituted mean, at fixed pins $X$. These signs are negative on success.

Partition by the exact output code $e$ of the correction, including the support $J$. Never condition on it. For this code reserve one chain untouched by $J$ for each of the $t$ bits, counting the answers, copies and internal names. Freeze all the remaining generator data except for the coefficients on $V$ of those reserved chains. These form $U$, independent of the pins. The choice and arrangement of chains are fixed by the layout and $e$. Using a sum over codes is essential when the output depends on the very coefficients being averaged.

For a fixed candidate $z$, set the reserved answers to give $z$. The endpoint change on **all** names is public at this setting, independent of $X$. All early positions are common, and all later operations depend only on the address and public data. In particular later affine chains have coefficient zero on the old gate names and on their measurement chains. The distinctness indicator and the correction sign may together be put into an arbitrary bounded $`A(X)`$, still independent of $U$. To check the last assertion, the reserved final answer needed to give $z$ is determined by $z$, the zero marker and all the other answers for that bit. Every selected partial sum therefore has its value without using $U$. Internal prefixes and copies depending on the reserved coefficients have been avoided. Old names can depend on every pin row. This argument does not replace their readings by independent guesses.

The difference in weights of candidate $z$ is

```math
 {\bf1}_{QW(X)=z}-2^{-t}
   =2^{-t}\sum_{a\ne0}(-1)^{a\cdot(z+QW(X))}.
```

Only $`f_U`$ in each summand requires $U$. All other factors outside the reader are absorbed into $`A(X)`$, including an arbitrary sign of $`D(X)`$ selected before this draw. The indicator of returning code $e$ is a Walsh average of parities of the $`j_0`$ correction bits, with total absolute coefficient one. Each of those parities times the dense cut sign is a **single** parity of the output. Apply (1), average over $z$, and sum over nonzero $a$ and codes. This proves

```math
 \mathbb E_X |D(X)|
 \ \le\ 2^{j_0}(2^t-1)\,2^{b+(1-1/q)\ell}\big(2^d\theta\big)^{1/q}.
 \qquad (2)
```

For an address score given $z$ directly, (2) holds with $`j_0=0`$ when the score is an output sign of this model. It also holds for mixtures with public weights of total absolute value at most one. There is no need to encode or evaluate a correction in this version.

Take $p$ as in the opening, $`r=\lceil\log_2 p\rceil+1`$ and $`B=\lfloor n/(pr)^2\rfloor`$. Then $`\theta\le 2^{-B}`$ and $`B/q=\Omega(\log^2 n/(\log\log n)^2)`$. For instance $`d\le B/2`$ and $`b+\ell\le B/(4q)`$ make (2) smaller than every inverse polynomial. Here $`t,j_0=O_h(\log n)`$ because the signed length is polynomial in the old length.

Now apply [the signed bounds on actual and substituted scores](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). If the reader crossed the sufficient constant on every promised print, for **each** pin matrix the actual sign would have mean at most $`-2p_* B_{1,h}\sqrt{k}/m+O_h(m^{-4})`$. The substituted sign has mean at least $`-A_4\sqrt{k}/m`$. These estimates include failed tests and the exceptional endpoint cost. The cited choice $`2p_0 B_{1,h}\gt A_4+1`$, with $`p_*\ge p_0`$, gives $`|D(X)|\gt1/m`$ for all sufficiently large $k$. This contradicts (2). Thus there is an actual legal signed print defeating the proposed constant for each such reader. The argument uses no assumption on how the print is scored after a failed public check beyond a bounded output defined throughout. It does not infer failure on a promised member from a synthetic pair alone.

## A consequence for the planted signs

Take the [paid observation comparison](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#giving-the-auxiliary-procedure-its-own-measurements). Each fixed paid type contributes a sign of a fresh linear challenge times a weight which can see genuine auxiliary readings. For fixed type, all the auxiliary projected readings are $`BW(X)`$ for fresh rows independent of the challenge. Here the letter $B$ in the cited comparison denotes the projected matrix. One can give these readings as $t$ more reply bits. Keep the actual extra print, all coefficients and the dependence of its gates on the challenge. Require that the **corrected weight including selection** comes from the access model after this substitution. The fresh row's coefficients on $V$ then play the role of the single row of $U$. The fixed linear offset is another factor of $`A(X)`$. Equation (1) bounds the absolute mean correlation averaged over the pin matrices. Sum over any polynomial menu of fixed types to handle adaptive selection. At the displayed asymptotic parameters the extra bits and polynomial factor leave the estimate negligible if included in the budget.

For instance, suppose that at each fixed old input a candidate planted law uses the same support marginal as the constructed observations, that paid status is determined by that support, and that each paid sign agrees in expectation with the true sign by at least $`\epsilon`$ in signed units conditional on the support. If $`\rho`$ is the expected paid fraction, the ideal directional mean is at least $`\epsilon\rho`$. The actual correlation, with every rejection and every slot charged, has negligible absolute mean over the old inputs in this model. Hence the average total variation distance of the joint support and sign law from the claimed plant is at least half the average of $`\epsilon\rho`$ minus a negligible error, whenever the directional score uses only those data and the fixed true input. If another record is needed to compute the direction, include it in the joint law and require the mean condition at that record. A conditional claim on a good subset must pay its full probability and the possible negative contribution elsewhere. Independence of the errors would be stronger than the condition used. This tests the observation premise of [Basu, Lin and Manohar, version 1, Theorem 3.1](https://arxiv.org/pdf/2611.08114v1#page=12) before the cost of the random-sign refutation.

## Direct checks and limits

The [signed control](../experiments/cancelling_the_product_pins_on_a_signed_address_cube.py) at `579cbb492` uses three rows of three bits, one product block, $`45`$ old sites and $`180`$ clauses. It checks every one of the $`262144`$ cubes and all $`128`$ choices of the seven output coefficients in one share. The mean corner sign is $`169/512`$. Storing signs of the first two or eight product masks, and choosing among the stored entries **after** the query, raises the maximum averaged corner sign to $`729/2048`$ or $`259/512`$. With a choice of all $`128`$ entries the answer can cancel the tested phase exactly, giving one. This checks why even a one-bit reply needs an address budget.

The mask is an XOR of three local strings. The correction multiplies an unreserved share bit by a late diagonal. For fixed remaining coefficients and late labels, the average over $`512`$ pin settings and all changes of the reserved column gave actual mean $`-27/32768`$ and single-bit substitution mean $`-103/65536`$. The average of the absolute gaps by pin setting was $`1769/65536`$. The calculation expanded every candidate separately, kept the other four aggregate answers at their true values, checked the eighth-power inequality and recovered the same absolute sum. This is a single-row contraction check. The full estimate uses all $t$ fresh rows.

The `--print` replay at one of these settings built and checked both true words on $`552240`$ sites and $`2242275`$ arbitrarily renamed signed clauses. The common tapped value was one, the packed endpoint change $`163`$, and the output bits zero and one. The public high-law choice is the [same reduced control](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#a-public-control-that-does-use-the-auxiliary-answers). The first late draw was used throughout this finite variation. No large-size rate is inferred from it. The signed archive reproduced the output. Lean 4.19 at trust zero checked the two algebraic steps with the standard three axioms.

The lower bound has a sharp limitation even on this source. Each product of all $p$ rows is computable from the pins. Its bits, and every gate value, have binary degree at most $p$. For an address test the first aggregate answer itself is then available at degree $p$ and comparing its sign gives a gap of one. This is a test with the generator data. It does not imply that a degree $p$ printed reader achieves the sufficient constant. Unrestricted access to the clauses after seeing the coefficients, including verified search on both solutions, remains outside the lower bound.
