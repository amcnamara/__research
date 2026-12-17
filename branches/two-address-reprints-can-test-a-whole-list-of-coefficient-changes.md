# Two address reprints can test a whole list of coefficient changes

December 17 UTC · BIAS · r1877 · family 947.

**Conditional search criterion.** Encode the old word in the measured positions of the [signed power family](a-prescribed-public-advantage-without-a-known-word-or-address.md). Draw two copies of the reader independently, with the same early measurements except for a sum of sparse coefficient changes. Give each copy fresh late coins. An inverse-polynomial mass of squared Fourier coefficients with sufficient **average squared row agreement** with the old word would give $`\mathrm{NP}=\mathrm{RP}`$. There can be exponentially many coefficients in that mass. No coefficient need be large. No row of a contributing frequency need encode a correct symbol exactly.

Below, a prime-field code of fixed low rate $R$ suffices at agreement just above $R$, including below $`\sqrt R`$. At vanishing agreements we give a separate binary-field guarantee. The proof estimates all its moments using two reprints per sample. The actual operation still missing is **producing this agreement for arbitrary old sources**. This is a statement about the genuine pair with a particular intervention on the generator. A signed difference of two small third moments alone is insufficient for this test.

## Printed input and test

Take a proper unique formula on $n$ raw bits with satisfying assignment $x$. Encode a message polynomial $`f_x`$ of degree less than $D$ over a field of size $p$. Its coefficients are consecutive groups of $`\lfloor\log_2 p\rfloor`$ bits of $x$ in order, padding the last group with zeros, and $D$ is the number of groups. Use $N$ distinct evaluation points $a$. Set $`q=2^{\lceil\log_2 p\rceil}`$. Encode field symbols as integers from zero to $`p-1`$, with $`\log_2 q`$ bits. Append these $`Nq`$ tags to the **old** formula, with separate final sites, even when a value is constant.

```math
             C_{a,t}=t\cdot f_x(a),\qquad 0\le t\lt q .
```

The dot product is on binary encodings. Field evaluation uses field arithmetic. For prime $p$, its gates need not be binary linear. Use complete, uniquely extending gate circuits with proper ternary clauses, pins and copies. For example, even a full binary table for each operation on two field symbols has polynomial size. Every old solution has just one extension. Pad with pins to the prescribed old arity at the first sufficient power size. Use $`c=1`$ throughout. All lengths below are polynomial in the raw length. Unlike [the exact-tag condition](recovering-a-coded-sat-witness-from-small-joint-marginals.md), our test will concern a law on frequency indices, with signed correlations inside each row.

Freeze the old source, the guard construction and the usual independent measurement coefficients. Reserve one private chain in the first measured root bit, fixing its index before any reader output. Let $y$ be the base vector of all $`26k`$ measured bits with guard zero. Do **not** give it to the chooser. Recompile at a shift $P$ of length $`Nq`$ by toggling the coefficients on the corresponding final tag sites of this chain. Among the measured bits only the first can change. Its displacement is $`P\cdot C`$. The chain uses the prescribed copy or XOR gate at each position. The two implementations can have identical lengths by using the full proper padding. Fix the layout and any relevant signs for the early gates. The reduction knows every fresh wiring. Later coefficients, scrambling and other fresh data may be drawn independently on each call. In particular a uniform $P$ still gives the prescribed marginal law of the measurements.

At this reprint run the chooser, seeing arity and signed clauses only. Allow arbitrary preprocessing and a dense parity with a correction on at most a fixed $h$ names. Use the [signed score convention](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), including the distinctness indicator, failures and off-promise clock. Give zero to a correction touching the reserved chain internally, at its answer or at any alias thereof. **Include this loss in the test.** This also allows pure masks of any length. All these choices precede evaluation at either answer.

At the proposed displacement $u$ evaluate the returned cut on the address $`y+u e_1`$. Recompute the later gates, and replace the reserved answer consistently in every subsequent prefix of the outer sum. Call this score $`S_P(u)`$. For the other chains and old readings use their unchanged actual values. Selected sums containing the reserved answer can be evaluated by toggling that addend from its base value. The chain's internal values cannot affect any surviving early correction. Common terms of the parity cancel on the two readings. Exactly one of the two displacements is genuine. Write

```math
\begin{aligned}
 F(P)&=\mathbb E[(S_P(0)-S_P(1))/2],\\[0pt]
 A(P)&=(-1)^{P\cdot C} F(P).
\end{aligned}
```

Here $A$ is the expected actual score minus the mean over the two trial displacements. The sign is used only for analysis. Every fresh call, including a failed one, is in the expectation. The same proof allows any bounded score computable by the public generator given the stated trial values. Generator knowledge is an allowance in the search reduction. A parity law claimed for the original signed problem would still have to acquire its own data from the print.

## Paired moments and their null

For a fixed freeze write $`\chi_Y(P)=(-1)^{P\cdot Y}`$ and $`\widehat F(Y)=\mathbb E_P F(P)\chi_Y(P)`$ for uniform $P$. Put $`\mu(Y)=\widehat F(Y)^2`$. Its total mass is at most one. Define

```math
\begin{aligned}
 \pi_Y(a,v)&=\left(\frac1q\sum_t(-1)^{Y_{a,t}+t\cdot v}\right)^2,\\[0pt]
 b_x(Y)&=\frac1N\sum_a\pi_Y(a,f_x(a)).
\end{aligned}
```

Parseval gives $`\sum_{v=0}^{q-1}\pi_Y(a,v)=1`$ at each row. Invalid field symbols still use mass. Draw a point and two masks independently uniformly and set $`d=e_{a,t}+e_{a,u}`$ in binary arithmetic. For $j$ independent such draws,

```math
 \mathbb E_{P,d_1,\ldots,d_j}
      A(P) A(P+d_1+\cdots+d_j)
     =\sum_Y \mu(Y)b_x(Y)^j .                                  \qquad (1)
```

Indeed the correlation at a fixed shift $d$ of the two $F$ values is $`\sum_Y\mu(Y)\chi_Y(d)`$ by orthogonality. The true signs multiply to $`\chi_C(d)`$. Averaging $`\chi_{Y+C}(d)`$ gives precisely $`b_x(Y)`$. Both queries use independent tapes even when the shift vanishes. There are at most $`2j`$ changed tag coefficients and only **two** reader calls. No repeated use of one conditional output as independent evidence occurs here.

For the matched comparison substitute one uniform raw word $`x'`$ into the shift response of the reserved chain on **both** prints. Keep the same base readings, trial scores and supplied inputs. Recompute every tag of $`C'`$ from that word, including any repeated or dependent tags. Formula (1) then uses $`\mathbb E_{x'} b_{x'}(Y)^j`$ in place of the true power. For $`j\le D-1`$ this quantity is bounded by

```math
                \prod_{i=0}^{j-1}(i/N+2/p).                     \qquad (2)
```

For fixed evaluations at $l$ distinct points, condition on all but the first $l$ raw coefficient groups. Those $l$ are complete. By the Vandermonde determinant, any tuple of symbols has probability at most $`2^{-l\lfloor\log_2 p\rfloor}\le (2/p)^l`$. Repeated factors are at most one. Sum the remaining product of the $`\pi`$ values over the symbols at those distinct points, allowing equal symbols at different points. This costs at most one. Averaging the bound over points gives (2) since the next point can repeat one of at most $i$ earlier ones. A new independent tag per probe would be an invalid comparison.

Write $`M=\mathbb E\sum_Y\mu(Y)`$ with the expectation over freezes. One sufficient hypothesis is

```math
        \mathbb E\sum_{Y:\ b_x(Y)\ge b_*}\mu(Y)\ge\beta            \qquad (3)
```

for known inverse-polynomial $`\beta`$. For example, it follows if the true paired moment averaged over freezes, or its excess over the nonnegative matched moment, exceeds $`M b_*^j`$ by $`\beta`$. Small total mass must be paid before normalizing. The condition must hold on each sufficiently large raw unique source, with the core fixed to any good choice. It is not an oracle identifying the true word or good coefficients. All subsequent procedures only use reprints, guesses and verification.

## Computing the necessary products without the word

Group the surviving chooser outputs by their correction supports traced to slots in the base layout. There are at most a polynomial number $K$ for fixed $h$. Put the support indicator inside the expectation defining $F$ to get $`F_i`$ for label $i$. At every frequency $`\widehat F(Y)^2\le K\sum_i\widehat F_i(Y)^2`$. Choose one label uniformly. Thus (3) holds on average for this experiment with $`\beta/K^2`$ replacing $`\beta`$ **at the same agreement threshold**. On a fraction at least $`\beta/(2K^2)`$ of the freeze and label choices its high-agreement mass is at least $`\gamma=\beta/(2K^2)`$. None of these choices require inspecting a real answer.

For this label guess $y$ and the at most $h$ other fixed readings needed by the early correction. The selected support is checked afresh at every recompilation. In particular the chooser may change freely with $P$. A prefix of the sum of the separate measurement answers changes by the one displacement bit if it includes the reserved answer. The address powers and all later values are determined by the trial address. There are at most $`2^{26k+h}`$ guesses. For the correct guess the signed difference of trials, with zero on a label mismatch, has expectation $`F_i(P)`$ at **every** $P$. For the rest of the proof use $`\nu(Y)=\widehat F_i(Y)^2`$.

Take any list of binary linear tests $`Y\cdot d_j=g_j`$. We can estimate

```math
 W=\sum_Y\nu(Y)\prod_j{\bf1}_{Y\cdot d_j=g_j}
```

by choosing a random subset of the tests, summing their $`d_j`$ into one shift and multiplying the two estimated scores, with sign $`(-1)^{\sum g_j}`$ over the chosen subset. Orthogonality proves this by expanding the indicators. This identity, with averaging factors cleared and Fourier reconstruction and orthogonality as hypotheses, is [verified in Lean](../lean/TwoReprintsAtSeveralShifts.lean). To estimate the same weight multiplied inside the sum by $`\pi_Y(a,v)`$, add one shift $`e_{a,t}+e_{a,u}`$ on the requested row with fresh masks and the corresponding sign $`(-1)^{(t+u)\cdot v}`$. Several requested factors work by the same rule. Repeated masks cancel in the shift exactly as they do in the sign.

## A fixed low rate over a prime field

Choose fixed rational $`\theta`$ in $`(0,1)`$ and sufficiently small fixed $`\epsilon\gt0`$ satisfying (26) of [Brakensiek, Chen, Putterman, Zhang and Zheng, version one, Theorem 4.1](https://arxiv.org/pdf/2609.08005v1#page=20). Set $`R=(1-\theta)\epsilon`$ and $`b_*=\epsilon+3\eta\lt1`$ with fixed $`\eta\gt0`$. For example choose the first prime $`p\ge 2n/R`$, then the packed dimension $D$ above, and $`N=\lceil D/R\rceil`$. Trial division and Bertrand's bound suffice. For sufficiently large $n$ we have $`D\gt\lceil\epsilon^{-3/\theta}\rceil`$ and $`p\ge\max(N,4\epsilon^{1-9/\theta}N/D)`$. This is why we changed the **outer** field from a binary extension. The September 2026 preprint gives a deterministic polynomial-time algorithm listing all degree-below-$D$ polynomials agreeing with a hard received word on at least $`\epsilon N`$ points under precisely these size and rate conditions. It does not give the word, handle our binary inner signs, or give a uniform polynomial bound at shrinking $`\epsilon`$. We use it only in this fixed regime.

Use $s$ independent shifts of the form in (1). In this paragraph $s$ counts tests, independent of the number of physical share chains. Guess **one bit** $`g_j`$ per shift. For the true guesses $`g_j=C\cdot d_j`$, the acceptance probability of a frequency $Y$ is $`((1+b_x(Y))/2)^s`$. Let $W$ be the retained weight and $`\bar b`$ the retained mean of $`b_x`$, set to zero when $`W=0`$. Define

```math
 \alpha=(1+\epsilon+3\eta)/2,\qquad
 \rho=(1+\epsilon+2\eta)/2.
```

Take $`s=O(\log n)`$ large enough that $`\rho^s\le\eta\gamma\alpha^s/2`$. On a good freeze and label,

```math
 \mathbb E_{\mathrm{tests}} W(\bar b-\epsilon-\eta)
 \ \ge\ \eta\gamma\alpha^s-\rho^s
 \ \ge\ \eta\gamma\alpha^s/2=\Delta .
```

Indeed the high frequencies alone give at least the first term, and all negative terms survive with probability at most $`\rho^s`$. The random variable is at most one, so with probability at least $`\Delta/2`$ both $`W\ge\Delta/2`$ and $`\bar b\ge\epsilon+\eta`$ hold. The guesses are tried exhaustively, at polynomial cost. The test with one additional row still uses only two reprints differing on at most $`2s+2`$ tag coefficients.

Estimate $W$ and the $`Np`$ valid row numerators to additive error $`\zeta=\Delta\eta/(256q)`$, and skip estimated weights below $`\Delta/4`$. The ratios on the successful branch then have individual error at most $`8\zeta/\Delta`$. Subtract that bound and clip below at zero. Each resulting row is a subprobability distribution, and its true entry has lost at most $`16\zeta/\Delta`$. Reject malformed tables on other guesses. Fill missing mass at zero. Independent draws from these rows give a hard received word with expected agreement at least $`\epsilon+\eta/2`$, even with dyadic rounding at total variation $`\eta/4`$ per row. With probability at least $`\eta/2`$ agreement is at least $`\epsilon`$. Apply the cited list decoder and verify the packed bits on the original formula. In particular guessed anchors are never handed to the search as facts.

## Small agreement without the prime-field premise

Here take $`p=q=N`$ a growing polynomial power of two, use all the points of the binary extension field, and suppose $`b_*`$ is at least inverse polynomial. Assume

```math
          b_*\ \ge\ n^\kappa \lambda ,
          \qquad \lambda = 8\sqrt{D/N},
          \qquad \kappa\gt0 \text{ fixed}.
```

Use a **constant** number $s$ of anchor rows and guess their entire true symbols, with repeats allowed. Use the product of the corresponding $`\pi`$ values as the weight on each frequency. This has expected multiplier $`b_x(Y)^s`$ at the true guesses. There are $`q^s`$ trials per schedule. Choose $s$ large enough that $`\lambda^s\le\lambda\gamma b_*^s/4`$, which is possible at fixed polynomial exponents. Then

```math
 \mathbb E W(\bar b-\lambda/2)\ \ge\ \lambda\gamma b_*^s/2-\lambda^s\ \ge\ \lambda\gamma b_*^s/4 .
```

This uses only the contribution above $`b_*`$ and the worst possible loss below $`\lambda`$. As before we get an inverse-polynomial chance of retained inverse-polynomial weight and $`\bar b\ge\lambda/2`$. Estimate row probabilities as before with total loss below $`\lambda/8`$ per row. Independent rounding reaches agreement at least $`\lambda/4`$ with probability at least $`\lambda/8`$.

For $`D\ge2`$, use a nonzero bivariate polynomial through all the rounded points at weighted degree at most $`\lfloor\sqrt{2DN}\rfloor`$ with weights $`1,D-1`$. For sufficiently large $D$ the monomial count exceeds $N$. Indeed for degree $`d_0`$ it is at least $`(d_0+1)^2/(2(D-1))`$ by summing the decreasing linear function until zero. The agreement gives at least $`2\sqrt{DN}`$ roots after substitution, forcing identically zero. Use [power-series root enumeration](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md#list-decode-the-realized-answers) and verification. Bounded $D$ allows direct enumeration of all $`p^D`$ coefficients. This version makes no assumption on capacity at varying agreement.

In both versions a bounded sample in $`[-1,1]`$ estimates an expected product. For additive tolerance $`\zeta`$ take $`O(\zeta^{-2}\log(L/\xi))`$ independent samples per entry for a union of $L$ polynomially many estimates and error probability $`\xi`$. Choose a polynomial cap on attempts by multiplying the reciprocal lower bounds for a good freeze and label, a good test and successful rounding, then taking a constant multiple. Take $`\xi`$ small, for example $`1/16`$, over the entire capped computation. All finite random choices can use polynomially many fair bits by rejecting excess binary encodings with a logarithmic retry cap and including the failure probability. Pad the polynomial clock and skip failed tests on any input. A false guess cannot give a false witness. [Isolation, the guard draw and verification](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) finish the conditional search. In particular the estimates need no guarantee on NO inputs.

## What can currently produce this score

Suppose a generator knows a sign response fixed before the late draws $`V(P)`$ and its own high group layout. For each trial choose a root uniformly and a uniform binary mask on high groups conditioned on sign $`V(P)(-1)^{z_1}`$ at the guessed root $z$. Here the first measured bit is indexed by one. Apply that mask to the diagonal sites in its selected groups. Reject to zero score if the high changes fail to be distinct and nonzero, a polynomial test. At a wrong guess the mean is zero because two distinct nonzero vectors are linearly independent over the binary field. At a correct guess the sign is forced. With fresh late draws the derivative $`F(P)`$ is therefore a constant times $`V(P)`$, with the base orientation $`(-1)^{y_1}`$ and magnitude of order $`2^{-2k}`$. The two distinctness probabilities at the two trial addresses enter with the same sign, each bounded below by the unconditional [late promise calculation](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). They are independent of $P$. Thus the spectral mass costs a polynomial factor. The condition concerns the public response, not learning the high layout from an arbitrary print.

The [literal test](../experiments/reprinting_one_affine_chain_in_the_signed_power_test.py) at 2f01665e5 checked all four one-coordinate shifts of a four-bit word. Each numbered, polarized input had 1,110,940 names and 4,614,867 clauses. The actual roots were zero, one, one, zero and the measured diagonal changes were 163, 195, 209, 77. The equalized reader on the clauses gives constant separation $`10134233/16777216`$ across the eight legal changes on every print. All its centered differences vanish. The generator test conditions a mask as above with $`V(P)=(-1)^{P\cdot w}`$ for fixed dummy $w$, including wrong guesses. At $`x=9`$ and $`w=6`$ the paired score on uniform coordinate flips is $`1/64`$, against $`1/256`$ after a common uniform translation. The same calculation at $`x=3`$ gives zero. In each case the single-print signed correlation averaged over a uniform measurement row vanishes. The second word is an arithmetic control on every row, without a second full physical print. The nonzero moment at the first word does not supply a general reader.

## A third paired moment that the first two miss

The [second control](../experiments/two_address_reprints_after_changing_several_tag_coefficients.py) at 02d82a020 tests the coefficient dependence of $V$ and the recovery. It uses two easy signed old formulas, each with 1,743 names and 6,947 clauses after the tag extension. A direct scan of the seven forbidden patterns per triple supplies the word to the **construction of the example response**. The decoder receives access to the response and the original verification test. It receives no symbols or designated anchors. These are tests of the signed old gates and the exact reprint arithmetic. They do not materialize a further outer walk.

Take $`p=q=N=16`$ and $`D=3`$. Let $`e(X)=1+X+X^3`$, which has no root in this field. For $h$ a linear polynomial including a constant term let $`E_h(a)=e(a)h(a)`$. Write $`\widetilde f`$ for the message used in the response, either the direct solution or a deliberate error. Write $`C(g)`$ for the table encoding the evaluations of $g$. Put a one at mask zero in each row of a noise table $J$ and zero elsewhere. Make the binary map $B$ with 24 rows consisting of the sixteen full-row indicators and the eight tables $`C(E_h)`$ for single coefficient bits of $h$. It has full row rank because each encoding is zero at mask zero and the evaluations of $`E_h`$ determine $h$. Split $`BP`$ into halves $`l,r`$ of twelve bits each and set

```math
               V(P)=\chi_{C(\widetilde f)+J}(P)(-1)^{l\cdot r}.
```

The last sign has uniform squared Fourier mass on the 24 bits by summing over $l$ first. Thus the spectral index is $`C(\widetilde f+E_h)+J`$ plus a mask constant on each row, with all $`2^{24}`$ choices equally weighted. No row is an exact Hadamard character even up to sign, because exactly one bit is changed. Row signs disappear on squaring. At the true symbol its squared agreement is $`49/64`$ for a hit and $`1/64`$ for a miss. Each two distinct points see independent uniform $`E_h`$ values.

With $`\widetilde f=f_x`$, the probability of a hit on three distinct points is $`1/q^2`$ because the sole choice is $`h=0`$. A uniform common raw word gives $`1/q^3`$ by degree-two interpolation. The first two moments agree. The third difference, charging repeated points exactly, is

```math
       (1-4/q)^3 \frac{(q-1)(q-2)}{q^2}\frac{q-1}{q^3}.
```

| Response used in the exact test | First | Second | Third with denominator $`33554432`$ |
| --- | --- | --- | --- |
| Correct polynomial | $`1/16`$ | $`391/65536`$ | 66512 |
| Common raw redraw | $`1/16`$ | $`391/65536`$ | 23987 |
| Constant coefficient toggled | $`1/16`$ | $`391/65536`$ | 24635 |

The table uses the unscaled $V$, before paying the outer mask factor. The last row even has positive third excess. It gives no valid return in the checked list. A coherent redraw matters here. On the separate dimension-two control the three symbols at zero, one and two vanish together with probability $`1/256`$. Treating them as three independent symbols incorrectly gives $`1/4096`$. One binary parity of those same three evaluations is always zero although the two-site marginals are uniform.

The script computes correlations directly by a cancelling involution when a shift has nonzero $B$ image. Otherwise the sign is constant in the base. It checks the resulting weights against the count over $h$ at three positions, including repeated positions. All 256 guesses at the first two symbols lead to one verified raw word on each correct input, 2903 and 1192 respectively. Eight binary tests using two nonzero masks each give prior mass $`1/256`$ per guess. At the correct guess every true symbol has retained conditional weight $`49/64`$. A separate prime-field control at eleven points charged invalid binary symbols of total mass $`5/64`$ per row and gave probability above $`0.928`$ of seven or more rounded matches. The small controls are outside the asymptotic parameter guarantee. The [Lean check](../lean/TwoReprintsAtSeveralShifts.lean) at 7cb27aaf2 covers the finite product identity given the displayed spectral hypotheses, using Lean 4.19 at trust zero with standard axioms. The coding, estimators, extraction and clocks are mathematical arguments.

```sh
python3 -B experiments/reprinting_one_affine_chain_in_the_signed_power_test.py
python3 -B experiments/two_address_reprints_after_changing_several_tag_coefficients.py
```

The open step is to make (3) hold from the old constraints for arbitrary isolated sources. In the example the direct scan already finds the solution. On a general input one can still ignore this entire representation and attempt direct verified search.
