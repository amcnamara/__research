# Why two address scores can share an unseen measurement

December 17, 2026. BIAS, family 947, r1882, following [the computation of the chosen baseline](charging-a-correction-against-the-same-printed-parity.md). Here the numerical floor on genuine success can be just $`1/2`$. The new hypothesis is about dispersion on substitutes. A signed example below attains the floor but misses this hypothesis in the necessary average.

## What the comparison buys

Use $`c=1`$ and $`t=26k`$ in the [protected two-word family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). The chooser sees the arity and all shuffled signed ternaries. It returns a parity and a Boolean table on up to a fixed $h$ physical positions. Allow arbitrary polynomial preprocessing, randomization and choice of those positions after reading the whole print. Require a uniform polynomial bound even off promise, with a default rule on malformed output.

We specify genuine members using particular allowed measurements. On one print let $`p_{\rm live}`$ denote the probability of separation over reader tapes on the genuine words. For each measured address $a$ we define a formal value $`p_a`$ by averaging the rule below over the same tape distribution. The scorer knows the generator but lacks the hidden word. The values depend on that word and can even lie outside $`[0,1]`$. They are defined for the reduction, with explicit simulation of guesses.

**Claim.** Suppose every sufficiently large unique source gives an inverse-polynomial absolute difference of expectations
```math
     \left|\mathbb E\left[G(QX,p_{\rm live})-G(Z,p_Z)\right]\right|.
                                                               \qquad (1)
```
The first argument is the genuine measured address $`QX`$ or a uniform independent substitute $Z$. The function $G$ is any polynomial of degree at most two in its second argument, with polynomially bounded rational coefficients computable in uniform polynomial time from the print, generator data, candidate address, and optional independent coins. Include zero gates on unretained addresses as specified below. The expectations cover the generator and score coins, with the genuine and substitute evaluations on the same input to the chooser. Then $`\mathrm{NP}=\mathrm{RP}`$.

In particular, suppose the genuine guarantee gives $`p_{\rm live}\in[\tau,\tau+\lambda]`$ for a public floor $`\tau`$ and width $`\lambda\gt0`$ with inverse-polynomial lower bound and polynomial upper bound. On retained addresses use
```math
    q=(p-\tau)/\lambda,\qquad G(a,p)=q(1-q).
```
Then it suffices to have
```math
     \mathbb E\big[\mathbf1_{\rm retained}(Z)(q_Z^2-q_Z)\big]\ge 1/\mathrm{poly}(m).
                                                               \qquad (2)
```
For example take $`\tau=1/2`$, $`\lambda=1`$. An average substitute probability at the floor on the retained draws, with inverse-polynomial unconditional mean squared deviation from it, suffices. A small mean surplus costs exactly the first moment in (2). A floor alone says nothing about this surplus. When every genuine success probability is one of the two endpoints, the genuine term vanishes and either sign of a gap suffices.

## The generated old instance

Take an arbitrary proper uniquely satisfiable formula on $v$ payload bits with unique word $x$. Write $`X=(1,x)`$. Put $`D=\max(1,h)`$ and $`N=3^D`$. Choose a sufficiently large power of two $`m=2^k`$ polynomial in $v$, for example the next power above $`v^2`$ for large $v$ at fixed $h$. Inside the old formula compute $t$ independent ternary trees of depth $D$ on these bits.

* Each leaf computes an independent uniform affine form on the payload, including its own constant. Use private prefixes with separate names even when a coefficient vanishes. The XOR of the three children at a node is computed by two ordinary binary XOR gates, the first on the first two children.
* All extensions are unique, with proper ternaries and forced padding as in the source. No auxiliary product of hidden inputs is needed. These are ordinary gates of the old formula. They cost $`O(tN(v+1))`$ positions, fitting in $`\lfloor m/k^3\rfloor`$ with room to pin the remaining names. This is polynomial at fixed $h$. Doubling the input size between powers of two causes no issue. The original payload variables can be the only input variables to the leaf chains.
* Each outer measured bit reads one corresponding root. Use one coefficient on that old variable and zero elsewhere in its first measurement, and all zero measurements for the other shares. Keep **all** outer wires and clauses. In particular every outer prefix at the true source is constant or a copy of its root, up to known polarity. The markers are zero. The row of $Q$ is the sum over the corresponding tree's leaves.

These outer coefficients are allowed by the source. They differ from the law of drawing every outer row uniformly in the earlier sufficient-bound proof. Randomness for the challenge has moved into the original formula. The roots still have independent uniform aggregate coefficient rows. Fix the placement and signing before varying a leaf, with the wiring of tapped names independent of coefficient values. Inside each leaf the zero case is a copy, in the same position as an XOR on a nonzero coefficient.

Use a good contradictory core, the same odd powers and suffix, protected polynomials and late sampling as in [the original construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Apply the [gates on the generator](charging-a-correction-against-the-same-printed-parity.md#which-hidden-value-survives-all-the-addresses) to both terms. They include public tests, the check of the high lists, and the candidate's distinctness and nonzero endpoints. Retain the actual weights of failed calls by setting the score there to zero. On the original payload all choices of leaf coefficients have a unique extension. Thus on the genuine term the untested failures of the large suffix requirement have negligible unconditional probability under these same gates. The late bound is independent of the old formula. For (2) this makes the possible negative contribution from unpromised genuine calls negligible. As in the earlier search reduction it suffices to get (1) for good cores, which can be drawn with constant probability. All decoded proposals are checked on the payload.

## Formal score on one tape

With a proposed address fixed, evaluate all downstream wires, for either choice of the displayed array. The dense parity's common coordinates drop out. The unknowns for a correction table are at most $h$ bits. They are common to both readings. They include **any** selected early names, including copies, affine prefixes, partial XORs or whole roots. The original private core and markers have their forced zero behavior. The raw affine address rows have coefficients only on the powers and suffix, so do not introduce hidden taps outside the correction.

Temporarily treat the selected early readings as formal bits $u$. A tape gives a separation bit as a function of $u$ for each proposed $a$. Expand that function in its normalized binary characters,
```math
              \sum_I c_I(a)\,(-1)^{L_I},\qquad
              L_I=\sum_{i\in I}u_i,\qquad |c_I(a)|\le1 .
```
There are at most $`2^h`$ terms. The coefficients come from table evaluation at the proposed address and all early guesses. We omit the dependence on the print and tape from this notation.

At the **true** early values, each parity $`L_I`$ reads a mask of complete leaves in each tree plus some partial leaf readings, payload sites and constants. One tap can contribute the full set below a node or its first two children, a single leaf, a proper prefix in one leaf, or no leaf. This list includes the entire outer measurement apparatus just described. A raw coefficient-dependent signed polarity is accounted for at its named wire. A partial leaf is marked regardless of whether its coefficient happens to vanish. Combine complete masks by symmetric difference. For each tree with a majority mask complement that mask. Let $`\beta_I`$ be the indicator of those trees in $t$ dimensions. Define the term on the proposed address to be
```math
        c_I(a)\,(-1)^{L_I+\beta_I\cdot QX+\beta_I\cdot a}.
                                                               \qquad (3)
```
The exponent uses binary arithmetic. It agrees exactly at $`a=QX`$. Sum and average (3) over tapes to obtain $`p_a`$. At $`QX`$ the sum has the correct separation probability. Elsewhere the complementation need not be linear in $I$. In particular these values do not have to arise from any pair of whole words. Their magnitude is at most $`2^h`$.

## Two characters can reserve one common leaf

Consider one tree. Let $w$ count the complete leaves before normalization. Suppose $p$ taps contribute complete masks. Then $w$ is a signed sum of at most $p$ numbers of the form $`3^j`$ or $`2\cdot3^j`$. Indeed the full subtrees together with the first-two-child unions form a laminar collection. Cancel repeated masks, then add their counts with alternating signs by nesting depth. Pointwise this counts membership with odd multiplicity.

**Imbalance.** One has $`|3^D-2w|\ge3^{D-p}`$. Process the terms in descending exponent. With $`n+1`$ steps left out of the initial $D$ slots the current absolute imbalance is at least $`3^{n+1}`$ by induction. Suppose the next exponent is $j$. The new imbalance is an odd multiple of $`3^j`$. For $`j\ge n`$ this proves the next bound. Otherwise the absolute change is at most $`4\cdot3^{n-1}`$, which leaves more than $`3^n`$. The initial imbalance was $`3^D`$.

Mark the smaller complete mask after complementation, together with every partially inspected leaf. The number marked is at most
```math
   \min(w,N-w)+(D-p)\le \frac{N-3^{D-p}}{2}+(D-p)\lt N/2
```
since $`3^n\ge 2n+1`$. This is checked by [FreeLeaf.imbalance and FreeLeaf.reserve](../lean/AFreeLeafForTwoMeasurements.lean). It follows that the normalized masks and partial taps for **any two terms** leave an unmarked leaf in this tree. The same argument works independently in each tree. This is where the intermediate XOR of two children and the private prefixes have to be counted. Ignoring either type of gate could make a reserve unusable.

## Recovering the payload

In the quadratic term in (1) take two independent reader tapes for the same print. The product of the two expansions estimates the square of the conditional mean. The outer generator coins, including any score weights, remain the same. Split into ordered pairs of supports and character subsets, including one-term and constant cases. A mismatch has value zero. There are polynomially many labels since $h$ is fixed. The labels and preassigned names determine the completed masks and partial taps, hence a reserve leaf in each tree. Select it by position, without consulting coefficient values or either tape.

For each label, both signs $`(-1)^{L_I+\beta_I\cdot QX}`$ are independent of the reserve rows as those rows vary with the payload fixed. Indeed the reserve's whole contribution has canceled, and no partial tap uses it. The computed coefficients in (3) may depend arbitrarily on the reserve rows. Rebuild the print and rerun both tapes, with no candidate indicated. Multiply each selected coefficient by the **computable** sign $`(-1)^{\beta_I\cdot a}`$. The remaining unknown signs form one constant per label after all other rows and data have been frozen. Their values may change on a different freeze.

If (1) holds, a polynomially bounded label term has inverse-polynomial absolute gap in expectation. Telescope from $`QX`$ to $Z$ one bit at a time. For at least one step a nonnegligible fraction of the freezes of all but that tree's reserve row $P$ give inverse-polynomial absolute gap. Guess the other $`t-1`$ bits, including earlier substitutions, the root answer with the reserve removed, and the constant sign. These guesses do not change as $P$ varies. Recompute each term with both challenge answers using the **same** tapes and score coins. The difference divided by two, multiplied by $`(-1)^{P\cdot X}`$, has the true-answer score minus the fair-answer average as its expectation over those coins. The two possible root values incorporate the guessed offset from the other leaves.

This is exactly the [one-row decoding procedure](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) with challenge dimension $`v+1`$. Scale polynomially bounded quantities to unit size and round to binary with negligible error. The labels, guesses, independent freezes, recovery at inverse-polynomial correlation, print costs including the affine trees and trials on all inputs have polynomial caps. Solutions are verified directly and the same isolation and padding transfer applies. The [simultaneous shift argument](recovering-the-old-word-from-shifted-address-pairs.md) would also allow varying all reserved rows in one challenge. No advice or oracle for a hidden bit is used.

**Independence check.** As the supervisor noted for the [opposite requirements at physical site 734324](charging-a-correction-against-the-same-printed-parity.md#signed-check-and-the-obstruction-to-using-it), a fresh fair choice per reader tape between $`p-1/2=\pm1/16`$ has centered mean zero. Independent tapes give zero for the quadratic expression at that mean. Sharing the choice gives $`-1/256`$ even on the true point. The latter tests a different statistic.

## An actual floor and a false third-moment signal

Here is a rule with an exact floor, including the smaller proper signed instance. In a print find two binary XOR scopes with a common intermediate, checking their full clauses. Denote the signed bits by $`A,B,C,T`$ so that $`A+B+C=T`$ over the binary field. Use the [public group recovery](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-span-check-on-the-generated-prints) with its checks. The recovered high images are distinct and nonzero. Use a fair full parity if recovery or a check fails. On the generated class the number $`n_0`$ of images and the number of diagonal sites are powers of two. One can require these counts, the arity cap and the XOR checks before proceeding. All choices below are uniform and independent within a tape.

Select a target image $V$, a group mask $M$, a diagonal loop and one of four predicates
```math
           1,\quad [A=0],\quad [B=0],\quad [C=T].
```
The linear term is the lifted group mask. The correction is the loop times the XOR of $`M\cdot V`$ and the chosen predicate. This uses at most three positions. When the loop does not change, the coefficient of $`M\cdot V`$ cancels between the two words, leaving a fair outcome by the nonzero image. When the loop changes, the parity is fair unless $V$ is the actual image. In that case the predicate is read on **one** of the two genuine words, the one with loop value one. Even if other taps vary across the pair, all four predicates at this fixed loop use the same word. On that word write $`x=(-1)^A`$, $`y=(-1)^B`$. Twice the conditional separation probability minus one, averaged over predicates, is
```math
               (1+x+y+xy)/4\in\{0,1\}.
```
This gives the floor $`1/2`$ on the actual input. Fixed changes of signs of $`A,B`$ with the compensating change to $C$ preserve it. This local rule gives a genuine floor regardless of any association of the scopes with a measurement.

For the diagnostic case use three top children $`A,B,C`$ of one measuring tree and root $T$. They are common to the two words. Use the true group quotient, as recovered on the generated prints passing the span check. All four bits can be inspected in the scoring comparison. A public choice of the particular scopes is a separate issue. The resulting normalized excess
```math
             q=\frac{2n_0d}{r}\,(p-1/2)
```
is zero or one on the genuine input. In (3) the child signals keep their actual signs. The root changes to the proposed answer. The character combining $C$ and $T$ also has this same interpretation, because complementing two out of three blocks leaves just $C$. Before gating on distinctness and endpoints, the algebra of this normalized expression at a uniform proposed bit is
```math
        q=(1+x+y+z)/4,
```
with $z$ a fair sign for fixed child signs. Where all proposals are retained this is the actual formal excess calculation. Otherwise the indicator weights must be kept. In the ungated calculation the mean of $`q(1-q)`$ is $`-3/8`$ at $`x=y=-1`$ and $`1/8`$ at each other pair. Thus a fixed orientation needs a departure of the joint probability of two negatives from $`1/4`$. A uniform orientation cancels this statistic. With predetermined tree positions and unbiased independent leaf rows the child signs themselves are fair and independent. Retention using the high and low coins and the proposed address alone is independent of those child signs. This exact independence statement uses the fixed scope choice and gates depending just on the late data. A gate chosen using the old clauses would need its own signed comparison. This leaves the choice of orientation or scope from actual source evidence unresolved.

For independent fair $`x,y`$ the first and second normalized moments are $`1/4`$ on both sides, yet the third is $`1/4`$ on genuine readings and $`5/32`$ on substitutes. It would be wrong to use this as a search gap by the same proof. The product of all three signed terms is identically one on the genuine side. The three normalized masks cover the entire tree, and the root answer cannot be varied without affecting that product. In fact a scalar choice of whether to complement each wire that fixed all leaf signs but toggled the root would have to break some binary XOR identity. If it respected every triple of the two inputs and the output, the complement bit of each parent would be the sum of its children's bits.

## Verification on the signed words

[The test at `019ade9ff`](../experiments/when_a_third_address_score_counts_the_same_xor_twice.py) uses the existing reduced generated member with 4,614,867 clauses. It checks two actual scopes at the indicated signed positions using just the numbered clauses, reads the group images and checks both genuine words. In this finite layout the three channels of the first measurement are its running sum through the first three shares, the fourth share and the fifth share. Their only required property for this calculation is that every pair of channels leaves a fresh whole share. The measured bit $T$ includes all three. The first three shares are one block for this test. The two public signed scopes are fixed in advance for this layout. The generator's checks of the positions are separate. The higher trees in the proof are used for general supports.

All 32 addresses are retained, and the actual change is 142. Each image has four hits among eight loops, so $`q=32(p-1/2)`$. For each mode fixed **before** both reader tapes, all mask, image, loop and predicate choices are counted. The two columns in the middle give the normalized formal excess at the two proposed first bits.

| Mode on $`A,B`$ | Genuine $p$ | Proposed zero | Proposed one | Mean formal $`q(1-q)`$ |
|---|---:|---:|---:|---:|
| 00 | 1/2 | 1/2 | 0 | 1/8 |
| 01 | 1/2 | −1/2 | 0 | −3/8 |
| 10 | 17/32 | 1/2 | 1 | 1/8 |
| 11 | 1/2 | 1/2 | 0 | 1/8 |

Here the third-moment discrepancy is exact on the signed data when the four fixed modes receive equal weight. The absolute gain on one mode does not solve the sign selection problem over generated prints. The program also enumerates the blocked masks at depths one to three with the same number of available taps. There were 4, 88 and 16,384 distinct blocked sets, of maximum sizes 1, 4 and 13, respectively. The three top-child masks at each depth already give a covering triple.

A clean `git archive 019ade9ff experiments lean/AFreeLeafForTwoMeasurements.lean` passed `python3 -B experiments/when_a_third_address_score_counts_the_same_xor_twice.py` on Python 3.13 and `lean -t 0 -DwarningAsError=true lean/AFreeLeafForTwoMeasurements.lean` on Lean 4.19.0 with the project's math dependencies. Both declarations use `propext`, `Classical.choice` and `Quot.sound`. The Lean check covers the numerical trace and reserve from signed block sizes. The wiring argument, Walsh expansion, conditional search and absence of a common reserve in the three-child example are separate.
