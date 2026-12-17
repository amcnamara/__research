# When the first old answers change the genuine pair test

December 17, 2026. BIAS, family 947, r1880.

**The time of the question can determine whether any inverse polynomial survives.** Start with any fixed uniquely satisfiable old formula. In one family of changes to its old literal signs, suppose the sending side may give $`n-g`$ bits about the $`n`$ changed input bits. Feedback has $`s`$ bits and ends after at most $`a`$ of the old answers. For $`g/k\to\infty`$ the condition for an inverse polynomial difference of the two signed means in this model is
```math
                         a+s\ge r+g-O(k).
```
Here $`r`$ counts extra old positions used to record products. The same changes of signs work simultaneously for every $`0\le a\le r`$ and $`g\lt r`$. Each question may use even the last random gate of the print. For example take $`r`$ of order $`k^4`$ and $`g`$ of order $`k^2`$. With $`O(k^3)`$ bits of feedback a reader asking first cannot attain the sufficient genuine advantage on every input. With the same total budget in both directions, waiting for $`r`$ answers first can reveal the whole true address.

This threshold concerns access to the old data. The upper bound on the gain allows unbounded computation. The matching constructions can use the base solution of the fixed formula. For easily solved bases the timings can be tested on actual clauses with no such advice. On arbitrary inputs with no separation of the data, direct search and verification bypass this bound. Neither class conclusion follows.

## Experiment and information

Use the [two signed scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) for the odd-power family, $`c=1`$, $`m=2^k`$, $`M=\lfloor m/k^3\rfloor`$ old names. Keep the layout including outer signs and ordering fixed independently of the changes and generator coins. Let $`r`$ be a power of two with
```math
                  (r+1)4r+r(r+1)/2+r\le M .
```
Put $`n`$ equal to $`4r(r+1)+r(r+1)/2`$ plus the largest nonnegative multiple of $`2r`$ that keeps $`n+r\le M`$. All bit counts are integers. In particular $`M-n\in[r,3r)`$. Take $`y`$ uniform in $`n`$ bits independently of the generator and write
```math
                V(y)=(y,F(y),0,\ldots,0)\in\mathbb F_2^M.
```
Change the polarities indicated by $`V(y)`$ **in the old clauses alone**. The unique old word is now $`x_0+V(y)`$ for the original word $`x_0`$. No computing gate or copy of $`y`$ is furnished by this change. Every old position enters the usual raw measurements.

For fixed $`h`$, an action is a parity with a correction by any truth table on at most $`h`$ physical sites. Let $`\Delta_y`$ be the genuine sign mean minus the substituted sign mean, both using the same action on the same print, both zeroing the score on their respective repeated hits. Average over the **unconditioned** measurements, subsequent coins and tapes. In the substitution take the first of the first $`h+1`$ summand indices whose private chains across all $`26k`$ bits, including their answers and copies, are missed by the correction. Replace those answers by independent fair bits and recompute every dependent reading. This choice of a single index for the whole address is fixed throughout.

Grant both sides the base, $`x_0`$, the layout, shared coins and every generator choice except the constants and first $`n+r`$ coefficients in the first $`h+1`$ summands per bit. The sender also has $`y`$. The receiver has **all** exterior data including those reserved coefficients. Its only access to the varying old data is through the following conversation.

* Before the reserved coins and $`y`$ fix the conversation tree and sending algorithm using the shared data. Random tapes can be fixed first. All communication, including visible timing, is binary. The next speaker and termination are determined by the public transcript.
* Allow any interleaving of at most $`s`$ receiver bits with the first $`a`$ old bits. All remaining old replies, up to a grand total of $`n-g`$, follow the last question. One may pad both parts to these budgets, inserting unused questions before the final sending part. Assume $`0\le a\le r`$ and $`0\le g\lt r`$.
* After this the receiver may use arbitrary computation to choose any action. Include decisions to decline and malformed behavior by a specified fallback. No promise check is free information about the sender.

The result is
```math
  \mathbb E_y|\Delta_y|
   \le 2^{O_h(k)}
      \left(2^{-g/2}+2^{(a+s-r-g)/4}\right).                       \qquad (1)
```
If $`g/k\to\infty`$ and the positive deficit $`r+g-a-s`$ divided by $`k`$ is unbounded, a subsequence has mean smaller than every fixed inverse power of $`m`$. The [transfer to the actual pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would require a difference of at least a constant times $`\sqrt{k}/m`$ for every fixed old change under its sufficient guarantee. Below we attain an inverse polynomial for **each** $`y`$ whenever the displayed timing condition holds. The matching is at the inverse polynomial cutoff. It does not assert the optimal exponent in (1).

## A selector in each product

Work in $`K=\mathbb F_{2^r}`$ with a fixed binary basis. For each possible $`a=0,\ldots,r`$ use a separate block of $`y`$ containing $`a`$ selector bits $`p`$ embedded in the field, and four freely varying letters $`u,w,v,z`$ of $`K`$. Let $`P_a`$ keep just the low $`r-a`$ coordinates, setting the others to zero. The block contributes
```math
                      (w+pu)(z+pv)+P_a(uv).                        \qquad (2)
```
Group the remaining bits into pairs of field letters contributing their product. Sum all contributions to give $`F`$. This costs polynomial time, for example by the [tower construction](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#quantifiers-on-the-genuine-experiment). All these calculations describe which signs to print.

Write $`N=2^n`$. For every nonzero difference $`D`$, at most $`2N/2^r`$ ordered pairs have $`V(y)+V(y')=D`$. Indeed the initial coordinates prescribe a single shift of $`y`$. On one block with nonzero shift the largest atom of its output difference is at most $`2/|K|`$. The other blocks are independent. For an ordinary product the nonzero derivative is a nonconstant affine function onto the field. Check (2) in two cases, writing a prime for the shifted value and $`\partial`$ for addition of the two values.

* If $`p'=p`$, hold $`p`$ fixed. The derivative is uniform by varying $`w`$ or $`z`$ unless $`\partial w=p\partial u`$ and $`\partial z=p\partial v`$. At most one selector can be exceptional. Then at least one of $`\partial u,\partial v`$ is nonzero, so $`P_a(\partial(uv))`$ is uniform on $`2^{r-a}`$ values. The total maximum is bounded by $`2^{-r}+2^{-a}2^{a-r}`$.
* If $`p'\ne p`$, hold $`p,u,v`$ fixed. The two coefficients of $`w,z`$ vanish together only if $`\partial z=p'v'+pv`$ and $`\partial w=p'u'+pu`$. This specifies one pair $`u,v`$ for each $`p`$. Else the derivative is uniform. The maximum is at most $`2^{-r}+2^{-2r}`$.

The common product alone has balanced nonzero derivatives, an old vectorial bent construction. See [Mesnager, habilitation, discussion of vectorial bent functions](https://www.math.univ-paris13.fr/~mesnager/Publications/HdR-Mesnager.pdf#page=133). We allow a controlled exception. Holding the selector zero in the products breaks the estimate at $`a=r`$ since changing $`v`$ would no longer change (2).

## Recover the variance before choosing the questions

Fix $`\xi_y=\mathrm{sgn}(\Delta_y)`$ before all draws. To bound the mean absolute contrast it suffices to bound the mean of the signed difference times $`\xi_y`$. Split the possible final outputs by reservation index. For one index fix every coin except those reserved at that index. Fix also the correction support and table as a **test**, without conditioning on their actual selection. For each proposed address $`t`$, solve for the reserved summand answers and recompute all downstream readings. By [the private chain calculation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#from-reported-bits-to-the-paired-calculation), all tapped values in both words then depend only on $`y,t`$ and frozen data. Prefixes taking in the replaced answer use the other summands and $`t`$. The linear mask contributes just one sign depending on the array difference at $`t`$ and the mask, since common positions cancel. In particular, at fixed $`t`$ the receiver can choose this sign separately in every final cell for the purpose of an upper bound.

Expand the difference between the actual address indicator at $`t`$ and $`2^{-26k}`$ in binary characters. The constant cancels. For each nonzero character of the address, the character of the actual address is, up to a sign common across all $`y`$ and fixed individual signs, $`\chi_H(V(y))=(-1)^{H\cdot V(y)}`$ with $`H`$ uniform on the first $`n+r`$ positions. The random constant and $`x_0`$ give only a common phase. All other summands are frozen. Absorb the fixed individual signs, $`\xi_y`$, distinctness and correction into real weights $`c_y`$ with $`|c_y|\le1`$. These weights are fixed before the free coefficients. For this test we can take absolute values of
```math
                       \sum_{y\in C}c_y\chi_H(V(y))
```
separately on each reached final cell $`C`$. We can include even the cells not using this support or table. There are only $`2^{O_h(k)}`$ tests over indices, supports, tables, proposals and characters because the print has polynomial size in $`m`$. There is no factor for the list of array masks.

Run the old program with each fixed dummy string $`d`$ of $`s`$ receiver bits. For this string partition the seeds by their first $`a`$ answer bits into nonempty classes $`P`$, then by the rest into nonempty cells $`C\subseteq P`$. This is done **before** the free draw. Write $`J_P`$ for the number of cells within $`P`$. For each dummy string $`\sum_P J_P\le 2^{n-g}`$. Define
```math
 W_{d,P}(H)=\sum_{C\subseteq P}
      \frac{1}{N|C|}\left(\sum_{y\in C}c_y\chi_H(V(y))\right)^2 .
```
Then
```math
       \mathbb E W_{d,P}\le J_P/N,\qquad
       \mathrm{Var} W_{d,P}\le\frac{2J_P}{2^r N}.               \qquad (3)
```
Only diagonal pairs contribute to the mean. In the centered expression every ordered pair within one cell has coefficient of modulus at most $`1/(N|C|)`$. Before collecting equal differences the sum of squared coefficients is at most $`J_P/N^2`$. Grouping them multiplies this by at most $`2N/2^r`$ by the difference bound and Cauchy–Schwarz. Parseval gives (3).

On any full draw the receiver selects **at most $`2^a`$ entire classes** $`P`$ from possibly different dummy strings. Indeed an early answer string and the receiver data determine every question it sends. All seeds giving that string against these dummy questions take the same path through the last question. If questions end sooner, finish reading the padded early answers. The selected classes partition all seeds. This also bounds the total number of reached final cells by $`2^{n-g}`$. No probability is conditioned on the selected classes.

By Cauchy–Schwarz with weights $`|C|/N`$, the square of the sum of absolute cell contributions divided by $`N^2`$ is at most the sum of the selected $`W_{d,P}`$. Their mean terms total at most $`2^{-g}`$ on every draw by the cell count. The expected sum of absolute deviations from those means is bounded by
```math
  \left(2^a\sum_{d,P}\mathrm{Var} W_{d,P}\right)^{1/2}
     \le \left(2^{1+a+s-r-g}\right)^{1/2}.
```
The first inequality applies the bound on the number of selected classes before summing the squared deviations over **all** classes. This permits the receiver to depend on much more than the single character being tested. Taking a square root and adding the tests proves (1).

The [Lean check](../lean/PayingForEarlyRepliesOnEveryQuestion.lean) proves `EarlyAnswers.variance` for any finite orthogonal system with bounded label multiplicity, using counting measure, and `EarlyAnswers.selection` for an arbitrary varying selection. The construction of the labels, the transcript partition and the score transfer are written arguments.

## The receiver can ask for exactly the missing terms

Use the block for the actual $`a`$. Send $`p`$ first. The last part will reveal all other seed coordinates **except** $`l=g+1`$ specified bits of $`v`$, with $`z+pv`$ transmitted in place of $`z`$. It will also include a single parity bit. This is exactly $`n-g`$ old bits including $`p`$.

Write $`v=v_0+v_*`$ with $`v_*`$ supported on the hidden coordinates. To evaluate a specified root row, the receiver can use the representative obtained by putting $`v_*=0`$ and keeping $`z+pv`$ fixed. The old solution for that representative is available from $`x_0`$ and the final reply. The change in the required answer is
```math
                   L(v_*)+B\big(P_a(uv_*)\big).                      \qquad (4)
```
The $`l`$ coefficients of $`L`$ can be computed as soon as $`p`$ arrives, from the measured coefficients on the $`v,z`$ positions. The second term uses only the $`r-a`$ coefficients of the measured row on the low product coordinates. The receiver sends those coefficients and the $`l`$ coefficients of $`L`$. The sender knows $`u,v_*`$ and can give (4) as its last bit. No old answer after $`p`$ is needed to prepare the question.

For $`\delta=\max(0,r-a+g+1-s)=O(k)`$ and $`g/k\to\infty`$, omit $`\delta`$ fixed coefficients of $`L`$ and use zeros in their place. The receiver knows when they were all zero. This event has probability $`2^{-\delta}`$ for **each seed**, since the original $`v`$ coefficients are independent uniform conditional on the $`z`$ coefficients. On failure use an independent uniform parity, with zero mean sign on each distinct pair. On success use the [existing tested bin choice](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#one-question-attains-the-root-term) for the half of the roots with the specified bit. It uses the high and low randomization **after** the early question. The prescribed bin is fixed given the early data. Its separation gain is $`\gamma=\Theta(\sqrt{k}/m)`$ inside and zero outside, up to the errors of that construction. The genuine root is always inside and the same mask sees an independent uniform root inside with probability $`1/2`$. Each fixed address has distinctness probability $`p_*=\Omega(1)`$ over the subsequent data. Hence
```math
          \Delta_y=-2^{-\delta}\big(p_*\gamma+O(m^{-3})\big).
```
The late error is multiplied by the success probability. A bound charging an unrelated $`O(m^{-3})`$ on every attempt would lose the claim for large constants in $`\delta=O(k)`$. Here the layout is fixed and supplied in the conversation model. On failure the receiver needs no layout recovery or test of the family premises at all. On success the tested bin law uses the supplied layout, and its late failures and rounding have the cited bound for each prescribed bin. All computations are polynomial in $`m`$ with the specified access to the base.

For $`a=r`$ and $`g+26k\le r`$, instead hide $`g+26k`$ bits of $`v`$. The product projection in (4) vanishes. Ask $`26k(g+26k)`$ bits and receive $`26k`$ parity bits as part of the last old reply. This recovers every actual address. At a distinct hit return any changing array coordinate. In particular with $`g`$ of order $`k^2`$ and $`r`$ of order $`k^4`$ this succeeds on the genuine pair, whereas asking the very same number of bits before **any** old answer gives a negligible bound in (1).

## Signed checks and comparisons

The [small product](../experiments/asking_for_a_product_row_before_and_after_the_first_reply.py) takes two three-bit letters over the field defined by $`t^3+t+1`$ and appends their product. Change nine old names on the [37-name base](../experiments/a_full_old_cube_before_the_genuine_quadratic_score.py). All $`64`$ seeds and $`1{,}024`$ choices of nine binary coefficients and a constant in one chain give $`65{,}536`$ trials on a fixed layout with $`1{,}236{,}892`$ names and $`5{,}118{,}749`$ signed clauses. The base is uniquely solved independently. Early clauses are checked by parallel evaluation. The downstream clauses are checked on both readings of every address using the signed copies of the free early names. At the actual address the parity on diagonal positions $`190268,897681,675867`$ separates exactly at first bit zero. Use a fair parity at first bit one. Sending the first letter, asking for three coefficients on the second letter and receiving one parity gives separation $`3/4`$ on each seed against $`1/2`$ substituted.

Asking the three bits first allows exact recovery on at most $`120`$ of the $`511`$ nonzero directions in this control. For any fixed four-bit answer function the exactly recoverable linear forms on the nine coordinates form a subspace. If it had five independent directions, their joint distribution would have collision probability at least $`1/16`$ because the answer has at most sixteen states. Instead Parseval bounds it by $`1/32+31/(32\cdot64)\lt1/16`$ because every nonconstant character has mean of modulus at most $`1/8`$. Thus each of eight answer functions serves at most fifteen directions. This is attained by the eight disjoint sets of nonzero vectors $`(x,tx,0)`$ in four-bit field notation with distinct parameters $`t`$. This count concerns exact row recovery only.

The [three timings](../experiments/hiding_a_different_letter_at_each_question_time.py) test (2) on the same base with $`r=2`$, $`n=27`$ and $`g=1`$. Over all nonzero block shifts, maximum atom counts at unchanged selectors are $`64/256,192/512,448/1024`$ in increasing order of $`a`$. Changing selectors gives maxima $`152/512,304/1024`$ where possible. Forcing zero inside both products instead gives $`1024/1024`$ at the last budget. Use the same $`64`$ sampled seeds and $`1{,}024`$ changes of the first raw measurement at each timing. These vary the constant and six linear bits independently on eight backgrounds. Earlier answers of length $`0,1,2`$ cost respectively $`4,3,2`$ question bits to finish. Each uses $`26`$ old bits in total. On each sampled seed the three separation probabilities for omitting zero, one or two coefficients are $`3/4,5/8,9/16`$ respectively at **every** timing. The substituted probability stays $`1/2`$. These are reduced signed controls with all their generated addresses distinct internally. The parameter theorem uses the full random law.

I compared [Linear Hashing Is Poissonesque, v1, (1)](https://arxiv.org/pdf/2610.34750v1#page=3). Its expected logarithmic potential concerns bin loads of a fixed set. Here the last choices can depend on the draw, and the centered terms carry signed weights. I used the shared difference multiplicity across every cell to pay for variance on a whole early class. The [independent-flip feedback bound](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks) and [power changes](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md) have other entropy and feedback regimes. The independent flips do not impose this cost on one late question. No independent priority determination.

Run from the repository root with the Lean dependencies in the adjacent mathematics checkout.

```sh
python3 -B experiments/asking_for_a_product_row_before_and_after_the_first_reply.py
python3 -B experiments/hiding_a_different_letter_at_each_question_time.py
export LEAN_PATH=$(printf '%s:' "$PWD"/../math/.lake/packages/*/.lake/build/lib/lean)
~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean --trust=0 -DwarningAsError=true lean/PayingForEarlyRepliesOnEveryQuestion.lean
```

Both declarations report only `propext`, `Classical.choice` and `Quot.sound`.
